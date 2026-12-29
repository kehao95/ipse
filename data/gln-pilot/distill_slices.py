"""Distil two schematic proof slices of gln's Results/Main.lean."""
import os
import pathlib
import re
import subprocess
import sys

if len(sys.argv) != 4 and (len(sys.argv) != 5 or sys.argv[4] != '--directed'):
    sys.exit("usage: python3 distill_slices.py GLN_ROOT IPSE_BIN NEW_OUTPUT_DIR [--directed]")
G, B, D = (pathlib.Path(arg).resolve() for arg in sys.argv[1:4])
directed = len(sys.argv) == 5
S = (G / 'Results/Main.lean').read_text()
D.mkdir()
os.chdir(D)
def run(*args):
    return subprocess.check_output([str(B/args[0]),*args[1:]],text=True)
def put(name,text):
    (D/name).write_text(text+'\n')
def apply(f,*xs):
    for x in xs: f=f'A {f} {x}'
    return f
def arrow(*types):
    return ' '.join('P @'+t for t in types[:-1])+' @'+types[-1]
types='Root R1 R2 R3 A E Rec Valid K Packet Data Tail Hpair Rbound RHbound'.split()
ops={'tail1':('Root','R1'), 'tail2':('R1','R2'), 'tail3':('R2','R3'),
     'tail4':('R3','A','E','Rec','Valid','Packet'), 'atField':('Packet','K','Data'),
     'ram':('Data','Rbound'), 'dataTail':('Data','Tail'), 'otherTail':('Tail','Hpair'),
     'rh':('Hpair','RHbound')}
cases=[('ramanujan_selberg','L','Rbound'),('riemann_hypothesis_standard_and_pairs','R','RHbound')]
givens=[f'symbol {t} T' for t in types]+[f'given {f} {arrow(*ts)}' for f,ts in ops.items()]
leanTypes={
'Root':'S1 ∧ (S2 ∧ (S3 ∧ (S4 ∧ (A → E → Rec → Valid → (SA ∧ (K → (Rbound ∧ (SB ∧ (RHbound ∧ SC)))))))))',
'R1':'S2 ∧ (S3 ∧ (S4 ∧ (A → E → Rec → Valid → (SA ∧ (K → (Rbound ∧ (SB ∧ (RHbound ∧ SC))))))))',
'R2':'S3 ∧ (S4 ∧ (A → E → Rec → Valid → (SA ∧ (K → (Rbound ∧ (SB ∧ (RHbound ∧ SC)))))))',
'R3':'S4 ∧ (A → E → Rec → Valid → (SA ∧ (K → (Rbound ∧ (SB ∧ (RHbound ∧ SC))))))',
'Packet':'SA ∧ (K → (Rbound ∧ (SB ∧ (RHbound ∧ SC))))',
'Data':'Rbound ∧ (SB ∧ (RHbound ∧ SC))',
'Tail':'SB ∧ (RHbound ∧ SC)',
'Hpair':'RHbound ∧ SC',
}
leanOps={k:('And.left' if k in ('ram','rh') else 'And.right') for k in ops}
leanOps['atField']='(fun p k => And.right p k)'
leanOps['tail4']='(fun p a e r l => And.right p a e r l)'
ctor=r'\(\(MainClauses.ArithmeticGeometry.models\.([12.]+) a ε rec l\)\.([12]) F\)\.([12.]+)'
sources={}
lean=['set_option autoImplicit false','section','variable (A E Rec Valid K Rbound RHbound S1 S2 S3 S4 SA SB SC : Prop)']
for key,lab,goal in cases:
    nd=S.index('theorem '+key+' ')
    end=S.index('\ntheorem ',nd+1)
    m=re.search(ctor,S[nd:end])
    if not m: raise ValueError(key)
    if m[1]!='2.2.2.2' or m[2]!='2':
        raise ValueError(f'changed source application: {key}')
    selects={('1',):['ram'],('2','2','1'):['dataTail','otherTail','rh']}[tuple(m[3].split('.'))]
    fact=[v+lab for v in ['model','a','eps','rec','valid','field']]
    conditions=[*zip(fact,['Root','A','E','Rec','Valid','K'])]
    model,a,e,r,v,f=['@'+x for x in fact]
    input=apply('@atField',apply('@tail4',apply('@tail3',apply('@tail2',apply('@tail1',model))),a,e,r,v),f)
    body=input
    for op in selects: body=apply('@'+op,body)
    put(lab+'.q','\n'.join(['ipse1 question',*givens,*[f'given {n} @{t}' for n,t in conditions],f'goal @{goal}','end']))
    put(lab+'.proof',f'ipse1 proof\nterm {body}\nend')
    print(key,m[0],flush=True)
    stmt=m[0].replace('MainClauses.ArithmeticGeometry.models',fact[0])
    stmt=re.sub(r'(?<![\w.])(a|ε|rec|l|F)(?![\w.])',lambda x: dict(zip(['a','ε','rec','l','F'],fact[1:]))[x[0]],stmt)
    sources[lab]=(conditions,stmt,goal)
    print(run('ipse','check',lab+'.q',lab+'.proof','--save',lab+'.bundle').splitlines()[0],flush=True)
print(run('ipse-live','distill','research.ipse','--files','L.q','L.bundle','R.q','R.bundle'),flush=True)
def render(text):
    it=iter(text.split())
    def parse(scope):
        t=next(it)
        if t in ('P','L'):
            ty=parse(scope)
            v=('_arg' if t=='P' else 'arg')+str(len(scope))
            body=parse(scope+[v])
            return f'(∀ ({v} : {ty}), {body})' if t=='P' else f'(fun ({v} : {ty}) => {body})'
        if t=='A':
            f=parse(scope); u=parse(scope)
            # The projection constants have implicit proposition indices.
            return f'({f} {u})'
        if t.startswith('#'): return scope[int(t[1:])]
        if t.startswith('@'):
            n=t[1:]
            if n in leanTypes: return '('+leanTypes[n]+')'
            return leanOps.get(n,n)
        raise ValueError(t)
    result=parse([])
    assert next(it,None) is None
    return result
# Use precisely the native result with the target at the common field record.
listing=run('ipse-live','theory','research.ipse')
law=[line.split()[0].split('=')[1] for line in listing.splitlines()
     if 'goal '+arrow('Root','A','E','Rec','Valid','K','Data')+' ' in line]
assert len(law)==1
export='model-law'
print(run('ipse-live','theory','research.ipse',law[0],export),flush=True)
print(run('ipse','replay',export+'/law.question',export+'/law.bundle').splitlines()[0],flush=True)
pmatch=re.compile(r'^goal (.+)$',re.M)
tmatch=re.compile(r'^term (.+)$',re.M)
bundle=(D/export/'law.bundle').read_text()
# Use actual Lean conjunction operators and check both original source
# expressions and the emitted replacements in a schematic model.
data='Rbound ∧ (SB ∧ (RHbound ∧ SC))'
packet='SA ∧ (K → ('+data+'))'
mt='A → E → Rec → Valid → ('+packet+')'
for t,fields in [('Root',['S1','S2','S3','S4']),('R1',['S2','S3','S4']),('R2',['S3','S4']),('R3',['S4'])]:
    leanTypes[t]=' ∧ ('.join(fields+[mt])+')'*len(fields)
leanTypes['Packet']=packet
for op,ts in ops.items():
    if op in ('tail4','atField'):
        ps=[f'(p : ({leanTypes[ts[0]]}))']+[f'(x{i} : {t})' for i,t in enumerate(ts[1:-1])]
        leanOps[op]='(fun '+' '.join(ps)+' => p.2 '+' '.join(f'x{i}' for i in range(len(ps)-1))+')'
thm='theorem shared : '+render(pmatch.search(bundle)[1])+' := '+render(tmatch.search(bundle)[1])
lean.append(thm)
for i,(lab,(params,original,goal)) in enumerate(sources.items(),1):
    print(run('ipse','replay',lab+'.q',export+f'/{i}.rebuilt.bundle').splitlines()[0],flush=True)
    rb=(D/export/f'{i}.rebuilt.bundle').read_text()
    name=re.search(r'^def (\w+) ',rb,re.M)[1]
    ps=' '.join(f'({n} : ({leanTypes.get(t,t)}))' for n,t in params)
    lean.append(f'theorem original{lab} {ps} : {goal} := {original}')
    rebuilt=tmatch.search(rb)[1].replace('@'+name,'@shared')
    fieldParams='(A := A) (E := E) (Rec := Rec) (Valid := Valid) (K := K) (Rbound := Rbound) (RHbound := RHbound) (S1 := S1) (S2 := S2) (S3 := S3) (S4 := S4) (SA := SA) (SB := SB) (SC := SC)'
    leanOps['shared']='(shared '+fieldParams+')'
    lean.append(f'theorem rebuilt{lab} {ps} : {goal} := '+render(rebuilt))
    lean.append(f'#print axioms rebuilt{lab}')
    if directed:
        # Give the live engine only the question and its authorized rules.
        # The original and rebuilt proof bundles stay out of this workspace.
        db = f'directed{lab}.ipse'
        question_file = f'{lab}.q'
        run('ipse-live','add',db,lab,question_file)
        print(run('ipse-live','run',db,'--directed','--workers','1','--steps','1000'),flush=True)
        trace = run('ipse-live','show',db,'--trace')
        put(f'directed{lab}.trace',trace)
        if ' premise=' not in trace or 'goal @Data' not in trace:
            raise RuntimeError(f'no reverse request for Data in {lab}')
        proof = f'directed{lab}.proof'
        checked = f'directed{lab}.bundle'
        print(run('ipse-live','proof',db,lab,question_file,proof),flush=True)
        run('ipse','check',question_file,proof,'--save',checked)
        run('ipse','replay',question_file,checked)
        body = tmatch.search((D/proof).read_text())[1]
        lean.append(f'theorem directed{lab} {ps} : {goal} := '+render(body))
        lean.append(f'#print axioms directed{lab}')
lean.append('#print axioms shared')
lean.append('end')
put('Replay.lean','\n'.join(lean))
