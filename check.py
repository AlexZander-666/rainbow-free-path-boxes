"""Direct finite cross-check, independent of Lean. Run with Python 3."""
from itertools import permutations, product
from pathlib import Path
from collections import Counter

def dist(p,q):
    return sum(abs(a-b) for a,b in zip(p,q))

def count(c):
    triples=ap=detours=rainbows=0
    for x,y,z in permutations(c,3):
        triples+=1
        if dist(x,y)==dist(y,z):
            ap+=1
            detours+=dist(x,z)!=2*dist(x,y)
            rainbows+=len({c[x],c[y],c[z]})==3
    return triples,ap,detours,rainbows

rows=Path(__file__).with_name("counterexample.txt").read_text().splitlines()
assert len(rows)==6 and all(len(row)==7 for row in rows)
c={(i,j):letter for i,row in enumerate(rows) for j,letter in enumerate(row)}
assert Counter(c.values())==dict(B=4,R=37,G=1)
assert all(t==('B' if sum(x) in (0,2) else 'G' if sum(x)==11 else 'R') for x,t in c.items())
stats=count(c)
print("ordered, equal legs, off geodesic, rainbow",stats)
assert stats==(68880,8244,6268,0)
total=legal=match=0
for p in product((0,5),(0,6)):
    q=5-p[0],6-p[1]
    for a,b in product(range(12),repeat=2):
        for red,blue,green in permutations('RBG'):
            total+=1
            legal+=11-a-b>0 and (11-a-b)%2==1 and max(2*a+b,a+2*b)<5
            match+=all((v==blue)==(dist(p,x)==a) and (v==green)==(dist(q,x)==b)
                       and (v==red)==(dist(p,x)!=a and dist(q,x)!=b) for x,v in c.items())
print("tested, admissible, matches even without parameter restrictions",total,legal,match)
assert (total,legal,match)==(3456,96,0)
wrong=c.copy()
wrong[(0,0)]='R'
assert count(wrong)[-1]==0  # removing a whole layer leaves a valid coloring
wrong=c.copy()
wrong[(0,2)]='R'
assert count(wrong)[-1]>0
print('one-cell negative control detected')
