"""Count source declarations in a tracked gln checkout. Run from GLN_ROOT."""
import collections
import json
import pathlib
import re
import subprocess
files = subprocess.check_output(['git','ls-files','-z','*.lean']).decode().split('\0')[:-1]
headers, counts, deps, sorry = {}, collections.Counter(), {}, collections.Counter()
markers=re.compile(r'/\-|-/|--|"')
decl=re.compile(r'(?m)^[ \t]*(?:@\[[^\n]*?\][ \t]*)?(?:(?:private|protected|noncomputable|unsafe|local|scoped)\s+)*(lemma|theorem|axiom|example|instance|def|abbrev|structure|class|opaque)\b[ \t]*([^\s:(\[{]*)')
def clean(t):
    # Strip nested block comments, line comments and ordinary strings.
    out=[]; i=0; depth=0
    for m in markers.finditer(t):
        if m.start()<i: continue
        a=m.group()
        if depth:
            if a=='-/':
                depth-=1
                if not depth: i=m.end(); out.append(' ')
            elif a=='/-': depth+=1
        else:
            out.append(t[i:m.start()]); i=m.end()
            if a=='/-': depth=1
            elif a=='--':
                q=t.find('\n',i); i=q if q!=-1 else len(t)
            elif a=='"':
                q=re.search(r'(?<!\\)(?:\\\\)*"',t[i:])
                i=i+q.end() if q else len(t)
                out.append('""')
            else: out.append(a)
    out.append(t[i:])
    return ''.join(out)
for f in files:
    raw=pathlib.Path(f).read_text()
    s=clean(raw)
    key=f[:-5].replace('/','.')
    deps[key]=list(dict.fromkeys(re.findall(r'(?m)^\s*(?:(?:public|meta)\s+)?import\s+([^\s]+)',s)))
    ds=list(decl.finditer(s))
    level='challenge' if f=='Challenge.lean' else 'solution'
    for i,m in enumerate(ds):
        ty=m[1]
        counts[(level,ty)]+=1
        search=s[m.end():ds[i+1].start() if i+1<len(ds) else len(s)]
        if re.search(r'(?<![\w.])(?:sorry|admit)(?![\w.])',search): sorry[level,ty]+=1
    if f.startswith('Results/') or not deps[key] or all(x.startswith(('Mathlib','Lean','Init','Std')) for x in deps[key]):
        headers[key]=[(m[1],m[2]) for m in ds if m[1] in ('lemma','theorem')]
def reach(key):
    seen=set(); todo=[key]; external=set()
    while todo:
        q=todo.pop()
        if q in seen: continue
        seen.add(q)
        if q not in deps: external.add(q)
        else: todo.extend(deps[q])
    return len(seen-external),external
targets = json.loads(pathlib.Path('comparator.json').read_text())['theorem_names']
print('tracked Lean files',len(files))
print('comparator targets',len(targets))
print('comparator Results targets',sum(n.startswith('Results.') for n in targets))
print('counts',counts)
print('sorry/admit by source body (estimate)',sorry)
for k in ['Results.All','Results.Main','Results.Definitions','Results.Beyond','Challenge']:
    n,e=reach(k); print(k,n,len(e))
print('least dependencies Results modules with lemmas')
for k,names in sorted(((k,v) for k,v in headers.items() if k.startswith('Results.') and v),key=lambda kv:reach(kv[0])[0])[:24]:
    n,e=reach(k); print(n,k,len(names),names[:5],sorted(e)[:5])
