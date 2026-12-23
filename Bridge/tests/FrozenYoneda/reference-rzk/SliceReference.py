#!/usr/bin/env python3
"""Project the historic organizational sHoTT reference onto a closed executable slice.
Usage: python3 SliceReference.py SOURCE_CHECKOUT NEW_OUTPUT_DIRECTORY
Reads only exactly listed blob-verified files. Writes only in the new output
directory, which must not already exist. No downloads or commands are run.
The collector overapproximates lexical dependencies; the Rzk checker verifies
whether the result actually suffices. It is not an mRsk elaborator.
"""
import pathlib,re,hashlib,json,sys
from collections import defaultdict
if len(sys.argv) != 3: raise SystemExit(__doc__)
w=pathlib.Path(sys.argv[1]).resolve();result=pathlib.Path(sys.argv[2]).resolve()
if result.exists() or result.is_relative_to(w): raise SystemExit('Choose a NEW directory outside the source checkout.')
files=[]
for row in """c78554f1a0fdbb043e05ede640ffb509dfa98e33  src/hott/00-common.rzk.md
1bbda28859251cbee8701d422d9c3e9f815fc02c  src/hott/01-paths.rzk.md
d4e6a14cda741abae1a4713e2db0bb87e58f24be  src/hott/02-homotopies.rzk.md
58d310ce406ab9ecaa6f671f6cd445a842be49ff  src/hott/03-equivalences.rzk.md
49e3145e58e89ff95eef6f9e8f56a24c6e2dc4ab  src/hott/04-modalities.rzk.md
468758ebafec616599e3d47a79a889d694172df2  src/hott/05-half-adjoint-equivalences.rzk.md
d236c882710dbc5da7d1b36869a34c7cc8f27154  src/hott/06-sigma.rzk.md
c339ffb4b74e9d32ef1ebf27bb03f4890708af0b  src/hott/07-contractible.rzk.md
ba1126bf0040aebe6ad3ce4e6aac313543590a15  src/hott/08-fibers.rzk.md
f5fdfafd3fb156a80bf0f0820f272e79c6c960bc  src/hott/09-families-of-maps.rzk.md
b0319df19e96c51e97ef1fbacbf9cb005de9ee1f  src/hott/10-propositions.rzk.md
7bcb4a5e01932534b3d0450a190a8e63f1475893  src/hott/11-trivial-fibrations.rzk.md
adc7f7d6a3ef2a581bedc244701ba8d4156f9220  src/hott/12-homotopy-pullbacks.rzk.md
10100f4f513f3ac28526d5dfa8a4b5a50c766c52  src/simplicial-hott/02-simplicial-type-theory.rzk.md
4ed7f195a31f77d10148fc0264b77f112bb13a45  src/simplicial-hott/03-extension-types.rzk.md
a021ba9c13105e4aa9ecd856cb59830a5611d89a  src/simplicial-hott/04-right-orthogonal.rzk.md
a145982eda0fa1b5656356140601bd064c19c9f5  src/simplicial-hott/05-segal-types.rzk.md
e89a7dc9271c66f47e181fa047fdfb6046798600  src/simplicial-hott/06-2cat-of-segal-types.rzk.md
b983452c6a3bf944c750f47451269ed62b81aead  src/simplicial-hott/07-discrete.rzk.md
c9d8202dfa97d69baa35808787a5d1c93687807c  src/simplicial-hott/08-covariant.rzk.md
34d0598947aa84b14e1cb80f232da78c0dc06c95  src/simplicial-hott/09-yoneda.rzk.md""".splitlines():
 expected,relative=row.split();f=w/relative;raw=f.read_bytes()
 if hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest()!=expected:
  raise ValueError('Unexpected Git blob: '+relative)
 files.append(f)
result.mkdir();out=result/'sliced';out.mkdir()
cmds=[];named={};dups=[]
for f in files:
 blocks=[];start=None
 for i,l in enumerate(f.read_text().splitlines(),1):
  if l.startswith('```'):
   start=(i+1 if start is None and re.match('^```rzk\\b',l) else None);continue
  if start is None:continue
  if re.match(r'^\s*#\w+',l):
   blocks.append([i,l.strip()])
  elif blocks:blocks[-1][1]+='\n'+l
 ctx={};scopes=[]
 for i,b in blocks:
  kind,name=re.match(r'^#([^\s]+)\s+([^\s:(]+)',b).groups()
  if kind=='section':
   scopes.append((name,ctx.copy()));continue
  if kind=='end':
   assert scopes and scopes[-1][0]==name,(f,name,scopes)
   ctx=scopes.pop()[1];continue
  key=len(cmds);cmds.append(dict(key=key,p=str(f.relative_to(w)),i=i,k=kind,n=name,b=b,s=[v[0] for v in scopes],ctx=ctx.copy()))
  if kind in ('assume','variable','variables'):
   pre=b.split(':',1)[0].split()[1:];ctx.update({x:key for x in pre})
  if kind in ('define','def','data','postulate'):
   if name in named:dups.append(name)
   named[name]=key
   if kind=='data':
    for v in b.split(':=',1)[1].split('|'): named[v.strip().split()[0]]=key
 assert not scopes,(f,scopes)
# Token occurrence gives an overapproximation; emitted original scope headers
# retain only globals referenced in the signature/body or captured implicitly.
token=r"[^\s\(\)\[\]\{\}:,;|=→↦\\]+"
keep=set();used=defaultdict(set)
def walk(i):
 if i in keep:return
 keep.add(i);x=cmds[i];body=x['b'].split(None,2)[-1]
 for tok in re.findall(token,body):
  k=x['ctx'].get(tok,named.get(tok))
  if k is not None and k<i:
   if tok in x['ctx']:used[k].add(tok)
   walk(k)
for s in ['yoneda-lemma']:walk(named[s])
for p in files:
 rel=str(p.relative_to(w)); lines=['#lang rzk-1'];sc=[]
 for i in sorted(keep):
  x=cmds[i]
  if x['p']!=rel:continue
  ns=x['s'];j=0
  while j<len(sc) and j<len(ns) and sc[j]==ns[j]: j+=1
  b=x['b']
  if x['k'] in ('variables','variable','assume'):
   h,ty=b.split(':',1);vs=[v for v in h.split()[1:] if v in used[i]];assert vs
   kind=x['k'];kind='variable' if kind=='variables' and len(vs)==1 else kind
   b='#'+kind+' '+' '.join(vs)+' :'+ty
  lines+=['#end '+s for s in reversed(sc[j:])]+['#section '+s for s in ns[j:]]+[b];sc=ns
 lines+=['#end '+s for s in reversed(sc)]
 if len(lines)>1:
  t=out/(p.parent.name+'-'+p.name.replace('.rzk.md','.rzk'));t.write_text('\n\n'.join(lines)+'\n')
data=[{k:cmds[i][k] for k in ['p','i','k','n']} for i in sorted(keep)]
(out.parent/'manifest.json').write_text(json.dumps(data,ensure_ascii=False,indent=1))
print('blocks',len(keep),'globals',[(x['n'],x['p']) for x in data if x['k'] in ('assume','postulate')], 'duplicate defs',dups[:15]);print('files',len(list(out.glob('*.rzk'))))
