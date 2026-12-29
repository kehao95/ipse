"""All-declaration bootstrap for the current theory/ source layout (not a Lean parser)."""
import csv
import json
import os
import re
import sys
from collections import Counter
from pathlib import Path

DECL = re.compile(r'^(?:@\[simp\] )?(?:private )?(theorem|lemma) +(\S+)')
HEADER = "ipse1 network\n"


def require(test, message):
    if not test:
        raise ValueError(message)


def prepare(root, dst, modules, solved=None):
    """Remove every proof on discovery. On replay only restore the unclaimed bodies."""
    dst.mkdir()
    (dst / 'evidence').mkdir()
    (dst / 'rows').mkdir()
    (dst / 'fallback').mkdir()
    inventory = []
    for mod in modules:
        lines = (root / 'theory' / f'{mod}.lean').read_text().splitlines(keepends=True)
        out = ['import Survey\n']
        i = 0
        while i < len(lines):
            m = DECL.match(lines[i])
            if not m:
                out.append(lines[i])
                i += 1
                continue
            first = i
            # In this corpus let-bindings in signatures occupy separate lines.
            # Named arguments, e.g. (P := ...), precede the final delimiter.
            while ' :=' not in lines[i] or lines[i].lstrip().startswith('let '):
                i += 1
                require(i < len(lines) and lines[i][0].isspace(), (mod, first + 1))
            head, body = lines[i].rsplit(' :=', 1)
            signature = ''.join(lines[first:i]) + head
            i += 1
            while i < len(lines) and lines[i][0].isspace():
                body += lines[i]
                i += 1
            key = f'{mod}-{first+1}'
            require(body.strip() and not DECL.search(body), key)
            out.append(signature + ' := by ipse_trial "' + key + '"\n\n')
            if solved is None or key not in solved:
                (dst / 'fallback' / key).write_text(body.strip() + '\n')
            inventory.append(dict(id=key, module=mod, line=first+1, kind=m[1], short=m[2]))
        (dst / f'{mod}.lean').write_text(''.join(out))
    (dst / 'Audit.lean').write_bytes((root / 'theory/Audit.lean').read_bytes())
    require(len(inventory) == 324, 'theory/ changed: review declaration layout and baseline')
    (dst / 'inventory.json').write_text(json.dumps(inventory, ensure_ascii=False, indent=1)+'\n')
    return inventory


def slices(text):
    require(text.startswith(HEADER), 'missing header')
    for chunk in text[len(HEADER):].split('\nend\n'):
        if chunk:
            header, *lines = chunk.split('\n')
            kind, count, name = header.split(' ', 2)
            require(kind == 'slice', header)
            yield json.loads(name), int(count), lines


def closure(rules, seeds=()):
    ready = set(seeds)
    while True:
        new = {h for h, inputs, _, _ in rules if inputs <= ready} - ready
        if not new:
            return ready
        ready.update(new)


def frontier(count, rules, ready):
    """Counterfactual reachability only. No assumed leaf enters the proof network."""
    leaves = set(range(count)) - {h for h, *_ in rules}
    if 0 in ready:
        return 'closed', []
    if 0 in leaves:
        return 'root', []
    optimistic = closure(rules, leaves)
    if 0 not in optimistic:
        # Can the remaining blocked region be cut at reciprocal symmetry steps?
        pairs = {(h, next(iter(xs))) for h, xs, _, label in rules
                 if h not in optimistic and label == 'Eq.symm' and len(xs) == 1}
        symmetric = {i for i, j in pairs if (j, i) in pairs}
        if 0 in closure(rules, optimistic | symmetric):
            return 'symmetry', sorted(symmetric)
        return 'cycle', []
    single = sorted(i for i in leaves if 0 in closure(rules, ready | {i}))
    return ('single' if single else 'several'), single


def inspect(count, lines):
    """Independent reachability in the emitted graph. Cycles do not seed a proof."""
    rules = []
    tree = None
    for line in lines:
        if line.startswith('edge '):
            fields = line.split(maxsplit=3)
            k = int(fields[2])
            *inputs, source, label = fields[3].split(maxsplit=k+1)
            rules.append((int(fields[1]), set(map(int, inputs)), source, json.loads(label)))
        elif line.startswith('tree '):
            tree = list(map(int, line.split()[1:]))
    ready = closure(rules)
    gap, sites = frontier(count, rules, ready)
    return dict(nodes=count, edges=len(rules), ready=len(ready),
                root_rules=sum(h == 0 for h, *_ in rules),
                candidates=sum(v != '-' for _, _, v, _ in rules),
                used=sum(rules[i][2] != '-' for i in tree or []),
                root_reachable=int(0 in ready), proved=int(tree is not None),
                gap=gap, sites=','.join(map(str, sites)))


def collect(dst):
    inventory = json.loads((dst / 'inventory.json').read_text())
    prefix = dst / 'evidence/network.ipse'
    if not prefix.exists():
        prefix.write_text(HEADER)
    network = prefix.read_text()
    won = list(slices(network))
    success = []
    pending = []
    for row in inventory:
        path = dst / 'rows' / row['id']
        name, err = json.loads(path.read_text())
        require(name.endswith('.' + row['short']), (row['id'], name))
        row['policy'] = os.environ['IPSE_POLICY']
        row['name'] = name
        if err is None:
            match, size, lines = won[len(success)]
            require(match == name, name)
            success.append(name)
            status = 'proved'
        else:
            chunk = path.with_suffix('.slice').read_text()
            (match, size, lines), = slices(HEADER + chunk)
            require(match == name and lines[-1] == 'open', name)
            pending.append(chunk)
            if err == 'open' or err.startswith('Ipse search failed: unresolved '):
                status = 'open'
            elif err == 'Ipse slice budget':
                status = 'slice_limit'
            elif 'maximum number of heartbeats' in err:
                status = 'heartbeat_limit'
            else:
                raise ValueError(err)
        row['status'] = status
        row.update(inspect(size, lines))
        require(row['proved'] == (status == 'proved'), name)
        if status.endswith('_limit'):
            row['gap'] = 'unexpanded'
        if status == 'open' and row['root_reachable']:
            row['status'] = 'tree_limit'
    require(len(success) == len(won), 'unexpected proof')
    require(len(set(r['name'] for r in inventory)) == len(inventory), 'duplicate name')
    # Keep the successful prefix byte-exact: via indices count slices, even open ones.
    with (dst / 'survey.ipse').open('w') as f:
        f.write(network)
        f.writelines(pending)
        for row in inventory:
            f.write('data survey ' + json.dumps(row, ensure_ascii=False) + '\n')
    with (dst / 'results.tsv').open('w') as f:
        writer = csv.DictWriter(f, fieldnames=list(inventory[0]), delimiter='\t', lineterminator='\n')
        writer.writeheader()
        writer.writerows(inventory)
    print(dst.name, dict(Counter(r['status'] for r in inventory)))


def replay(root, dst, snapshot, modules):
    # Metadata only selects holes in our own sources. No file-provided Lean code.
    graph, sep, meta = snapshot.read_text().partition('\ndata survey ')
    require(sep, 'missing inventory')
    graph += '\n'
    rows = [json.loads(s) for s in meta.split('\ndata survey ')]
    solved = [r for r in rows if r['status'] == 'proved']
    inventory = prepare(root, dst, modules, {r['id'] for r in solved})
    require(len(rows) == len(inventory) and all(all(r[k] == v for k, v in item.items())
                for r, item in zip(rows, inventory)), 'changed theory inventory')
    order = solved + [r for r in rows if r['status'] != 'proved']
    blocks = list(slices(graph))
    require([name for name, _, _ in blocks] == [r['name'] for r in order], 'changed slice order')
    # The entire regenerated snapshot (including all open graphs, stop
    # classifications and metrics) must match byte-for-byte after replay.
    chunks = graph[len(HEADER):].split('\nend\n')
    (dst / 'expected.ipse').write_text(HEADER + ''.join(s+'\nend\n' for s in chunks[:len(solved)]))


def compare(path):
    def results(mode):
        with (path / mode / 'results.tsv').open() as f:
            return list(csv.DictReader(f, delimiter='\t'))

    cold, shared = results('none'), results('all')
    require(len(cold) == len(shared) == 324, 'different corpora')
    with (path / 'survey.tsv').open('w') as f:
        writer = csv.writer(f, delimiter='\t', lineterminator='\n')
        fields = ['status', 'gap', 'sites', 'nodes', 'edges', 'ready']
        writer.writerow(['id', 'name'] + [m+'_'+k for m in ('none', 'all') for k in fields]
                        + ['all_candidates', 'all_used'])
        for a, b in zip(cold, shared):
            require(a['id'] == b['id'] and a['name'] == b['name'], 'misaligned declaration')
            writer.writerow([a['id'], a['name']] + [r[k] or '-' for r in (a, b) for k in fields]
                            + [b['candidates'], b['used']])
    for rows in (cold, shared):
        print(rows[0]['policy'], dict(Counter(r['gap'] for r in rows)))
    print('added', [b['name'] for a, b in zip(cold, shared) if b['proved'] > a['proved']])
    print('lost', [a['name'] for a, b in zip(cold, shared) if b['proved'] < a['proved']])


if __name__ == '__main__':
    op, *args = sys.argv[1:]
    if op == 'prepare':
        prepare(Path(args[0]), Path(args[1]), args[2:])
    elif op == 'collect':
        collect(Path(args[0]))
    elif op == 'replay':
        replay(Path(args[0]), Path(args[1]), Path(args[2]), args[3:])
    elif op == 'compare':
        compare(Path(args[0]))
    else:
        raise SystemExit('expected prepare, collect, replay or compare')
