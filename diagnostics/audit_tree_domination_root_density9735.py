"""Exact independent graph-polynomial enumeration and rational sign certificates."""
from fractions import Fraction as F
from math import comb
from itertools import product
def mul(a,b):
 c=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]+=x*y
 return c
def add(a,b,sgn=1):
 c=[0]*max(len(a),len(b))
 for i,x in enumerate(a):c[i]+=x
 for i,y in enumerate(b):c[i]+=sgn*y
 while len(c)>1 and c[-1]==0:c.pop()
 return c
def power(a,n):
 c=[1]
 for _ in range(n):c=mul(c,a)
 return c
def formula(m,M,ell,typ):
 S=[comb(m,k)for k in range(m+1)]
 AU=mul([1,1],add(S,[0,1]));BU=add(AU,[0,0,1],-1)
 if typ=='U':A,B=AU,BU
 else:
  A=add(AU,[0]+BU);B=add(A,[0,0]+S,-1)
  assert A==add(mul([1,2,1],S),[0,1,2])
 return add(mul(power([1,1],ell),power(A,M)),[0]+power(B,M))
def graph(m,M,ell,typ):
 size=m+(2 if typ=='U' else 3);n=1+ell+M*size
 G=[set()for _ in range(n)]
 E=[(0,i)for i in range(1,ell+1)]
 for i in range(M):
  u=1+ell+i*size;w=u+1
  if typ=='U':E.extend([(0,u),(u,w)]+[(w,w+j)for j in range(1,m+1)])
  else:
   x,u,w=u,u+1,u+2
   E.extend([(0,x),(x,u),(u,w)]+[(w,w+j)for j in range(1,m+1)])
 for a,b in E:G[a].add(b);G[b].add(a)
 return G
def direct(G):
 n=len(G);rows=[(1<<v)|sum(1<<w for w in G[v])for v in range(n)]
 p=[0]*(n+1)
 for a in range(1<<n):
  if all(a&row !=row for row in rows):p[a.bit_count()]+=1
 while not p[-1]:p.pop()
 return p
def dp(G):
 # independent 3-state dominating-set DP by selected-size, then reverse.
 def calc(v,p):
  children=[calc(u,v)for u in G[v]if u!=p]
  All=[1];SelOrDom=[1];OnlyDom=[1]
  for S,D,N in children:
   All=mul(All,add(add(S,D),N))
   SelOrDom=mul(SelOrDom,add(S,D))
   OnlyDom=mul(OnlyDom,D)
  return [0]+All,add(SelOrDom,OnlyDom,-1),OnlyDom
 S,D,N=calc(0,-1);a=add(S,D)
 a=a+[0]*(len(G)+1-len(a));a=list(reversed(a))
 while len(a)>1 and not a[-1]:a.pop()
 return a
nexact=0;ndp=0
for m in range(1,7):
 for M in range(1,7):
  for ell in [1,2,3]:
   for typ in ['U','X']:
    G=graph(m,M,ell,typ);p=formula(m,M,ell,typ)
    assert p==dp(G),(m,M,ell,typ,p,dp(G))
    ndp+=1
    if len(G)<=18:assert p==direct(G);nexact+=1
print('PASS',nexact,'exhaustive omission enumerations,',ndp,'independent graph DP polynomial identities',flush=True)
def ab(z,m,typ):
 S=(1+z)**m
 if typ=='U':A=(1+z)*(S+z);B=A-z*z
 else:A=(1+z)**2*S+z*(1+2*z);B=A-z*z*S
 return A,B
def hazard(z,m,typ):
 A,B=ab(z,m,typ)
 if A==0:return None
 return 1-B/A
def sign_cert(z,m,M,ell,typ):
 A,B=ab(z,m,typ)
 if not A:return None
 beta=z/(1+z)**ell;K=-1/beta;a=1-B/A;p=M*a
 if not 0<K:return None
 if a>0 and a<1:
  if 1-p>K:return (-1,A) # (1-a)^M > K
  if 1/(1+p)<K:return (1,A)
 if a<0:
  x=-p
  if x<1 and 1/(1-x)<K:return (1,A)
  if 1+x>K:return (-1,A)
 return None
# Explicit rational target grid spanning both parities and regimes.
targets=[F(x,10)for x in range(-100,-1)if x not in (-20,-10,-5)]
rows=[];largest_digits=0
for z0 in targets:
 ell=1 if z0>-1 else 2;typ='U' if abs(1+z0)>1 else 'X'
 beta=z0/(1+z0)**ell;K=-1/beta
 if K==1:continue
 eps=min(F(1,40)*max(1,abs(z0)),abs(z0+1)/4,abs(z0+2)/4,abs(z0+F(1,2))/4)
 while any(((-1/(z/(1+z)**ell))<1)!=(K<1) for z in [z0-eps,z0+eps]):
  eps/=2
 lo,hi=z0-eps,z0+eps
 # Keep K on correct side and all A denominators constant by finite
 # sign certification at rational endpoints plus sign of A.
 for m in range(4,2001):
  a=hazard(z0,m,typ)
  if a is None or not a or (a>0)!=(K<1):continue
  r=abs(1+z0)
  M=int(abs(K-1)/abs(a))
  if not M:continue
  sl=sign_cert(lo,m,M,ell,typ);sh=sign_cert(hi,m,M,ell,typ)
  if sl and sh and sl[0]!=sh[0] and (sl[1]>0)==(sh[1]>0):
   # Since ell parity fixed and 1+z same sign, A^M constant
   # sign at endpoints guarantees P endpoint signs differ.
   rows.append((str(z0),str(lo),str(hi),m,ell,typ,str(M),sl[0],sh[0]))
   largest_digits=max(largest_digits,len(str(M)))
   break
 else:raise AssertionError(('no sign bracket',z0))
import json
from pathlib import Path
Path('tree_root_density_exact_brackets9735.json').write_text(json.dumps({'target_count':len(rows),'rows':rows},indent=2)+'\n')
print('PASS',len(rows),'exact rational real-root brackets across three regimes; max repetition digits',largest_digits,flush=True)
print('first',rows[0][:6],'last',rows[-1][:6],flush=True)
