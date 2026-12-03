import os
from pathlib import Path
_here = Path(__file__).resolve().parent
_base = Path(os.environ.get("BASE", _here.parent / "f6-14040"))
if "BASE" not in os.environ and not _base.is_dir():
    _base = _here.parent / "erdos64-baseline"
from collections import defaultdict, Counter
import sys
sys.path.insert(0, str(_base.resolve()))
from verify import G,f,n
S=set(map(int,Path(__file__).with_name('short.txt').read_text().split(',')))
assert len(S)==227
def charge(u,v,w):
 return (3 if f[v] in (u,w) else 4) if v in S else (4 if f[v] in (u,w) else 6)
def dfs(r,m,p,cost):
 if m==0:
  yield p[-1],p[1],p[-2],cost,p
  return
 for v in G[p[-1]]:
  if v>r and v not in p:
   yield from dfs(r,m-1,p+[v],cost+(charge(p[-2],p[-1],v) if len(p)>1 else 0))
def cert(k):
 npath=0
 hist=Counter()
 for r in range(n):
  D=defaultdict(list)
  for w,s,t,c,p in dfs(r,k,[r],0):
   D[w].append((s,t,c,p));npath+=1
  for w,vals in D.items():
   for i,(s,t,c,p) in enumerate(vals):
    for q,u,d,pr in vals[i+1:]:
     if s==q or t==u:continue
     total=c+d+charge(s,r,q)+charge(t,w,u)
     hist[total]+=1
 print('length',2*k,'halfpaths',npath,'cycles',sum(hist.values()),'minimum',min(hist))
 assert (sum(hist.values()),min(hist))=={8:(6786,65),9:(19435,69),10:(55224,77)}[k]
if __name__=='__main__':
 for k in (8,9,10):cert(k)
