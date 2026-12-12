"""Check the data printed in the Chinese proof using literal repetitions."""
import itertools,re
from fractions import Fraction as Q
from pathlib import Path
source=Path('完整证明.md').read_text(encoding='utf-8')
def rows(n):
    for line in source.splitlines():
        cells=[v.strip().replace('$','') for v in line.strip('|').split('|')]
        if len(cells)==n and cells[0].isdigit(): yield cells

def period(w,d):
    k,r=divmod(len(w),d)
    return w==w[:d]*k+w[:r]

def maxpower(w,exc=0):
    answer=Q(1)
    for i in range(len(w)):
        for j in range(i+2,len(w)+1):
            t=w[i:j]
            for d in range(1,len(t)):
                if d!=exc and period(t,d):
                    answer=max(answer,Q(len(t),d))
                    break
    return answer

def require(test):
    if not test: raise RuntimeError('table mismatch')

tbl=list(rows(3))
require(len(tbl)==10)
L,F=({a:row[idx] for a,*row in tbl[:3]} for idx in (0,1))
def subst(w,b):return ''.join(b[t] for t in w)
require([len(subst(L[a],F)) for a in '012']==[241,259,241])
for block in (L,F):
    obs=[]
    for a,b,c in itertools.product('012',repeat=3):
        if a==b or b==c:continue
        t=subst(a+b+c,block)
        for i in range(len(block[a])):
            obs.append((t[i:i+11],(a,i)))
            for d in range(1,11):require(not period(t[i:i+2*d],d))
    require(all(x!=y or p==q for (x,p),(y,q) in itertools.combinations(obs,2)))
    print("positions",len(obs),"distinct",len(set(x for x,_ in obs)))
for n,w,b in tbl[3:]:
    require(len(w)==int(n) and w.endswith('2') and maxpower(w+w,len(w))-1==Q(b))
    print("seed",w,"off-period ratio",b)
subs=dict(zip(('f_1','f_2','f_3'),[dict(zip('012',l)) for l in [('0','1','12'),('0','1','212'),('0','12','102')]]))
end=Q(4,3)
for n,w,f,b,c in rows(5):
    x=w+'2'+w
    y=subst(x,subs[f])
    require(maxpower(x)==Q(c) and maxpower(y)==Q(b) and end==Q(b) and int(n)==len(w)+1)
    print("N",n,"interval",b,c)
    end=Q(c)
require(end>2-Q(1,27))
print('Printed tables agree with direct block repetition on all factors.')
