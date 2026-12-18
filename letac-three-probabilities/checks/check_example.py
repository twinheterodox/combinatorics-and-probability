"""Check the examples in Sections 1, 4 and 5 by exact arithmetic."""
from itertools import combinations_with_replacement
from collections import Counter
from pathlib import Path
import json

# The indeterminate represents the root of X^3+X^2+3X-1.
cells = {'1': (0,0), 'a': (1,0), 'b': (0,1), 'u': (2,0), 'v': (0,2),
         'w': (1,1), 'L': (2,1), 'G': (1,2), 'Z': (2,2)}
names = {v:k for k,v in cells.items()}

def twice(first,second):
    coeff = [0]*5
    for i,x in enumerate(first):
        for j,y in enumerate(second):
            coeff[i+j] += x*y
    for j in (4,3):
        for k,c in enumerate((1,-3,-1)):
            coeff[j-3+k] += coeff[j]*c
    assert all(x%2==0 for x in coeff[:3])
    return tuple(x//2 for x in coeff[:3])

def crossing(pair):
    (a,b),(c,d) = map(cells.get,pair)
    return ''.join(sorted([names[a,d],names[c,b]]))

if not __debug__:
    raise RuntimeError('Run without -O')
A=[(2,0,0),(0,2,0),(1,0,1)]
B=[(2,0,0),(2,-2,0),(1,-2,1)]
weights={k:twice(A[i],B[j]) for k,(i,j) in cells.items()}
assert list(weights.values()) == [(2,0,0),(0,2,0),(2,-2,0),(1,0,1),(1,-2,1),
                                 (0,2,-2),(0,2,2),(1,-2,-3),(-1,4,1)]
rows=['uLG','uvGZ','uvw','avLG','avvw','ab']
possible=set()
count=0
for k in range(1,5):
    for r in combinations_with_replacement('abuvwLGZ',k):
        count+=1
        if tuple(map(sum,zip(*(weights[t] for t in r))))==(2,0,0):
            possible.add(''.join(sorted(r)))
assert count==494 and possible=={''.join(sorted(r)) for r in rows}
paid=['vu','Gu','uZ']
assert {crossing(p) for p in paid} == {'1Z','Za','Zu'}
for r in rows+['1']:
    assert sum(t in '1au' for t in r)<=1
assert all(set(crossing(p))<=set('1au') for p in combinations_with_replacement('1au',2))
def score(row):
    c=Counter(row)
    return sum(c[a]*c[b] for a,b in paid)-c['Z']

scores = [score(r) for r in rows]
assert scores==[1,2,1,0,0,0]
# The singleton u can be split into a and v. The mixed cell Z is unchanged.
def mass(row):
    return tuple(map(sum,zip(*(weights[t] for t in row))))

assert mass('av')==weights['u']
assert mass('avvGZ')==(2,0,0) and score('avvGZ')==-1
# The explicit proof uses the very same vector as the general verification.
proof = json.loads(Path(__file__).with_name('certificates.json').read_text())
order = sorted(cells,key=cells.get)
vec = [-int(i=='Z') for i in order]
vec += [int(i+j in paid or j+i in paid)
        for i,j in combinations_with_replacement(order,2)]
assert proof['[[-1,3,1],2,[1,0,1],[1,-2,1]]'] == [[1,vec]]
print('Worked example: 494 multisets, 6 solutions. Scores',scores)
print('Five-term row: weight 1, score',score('avvGZ'))

# A different cubic in Section 4.4. Enumerate its rows directly in the
# power basis, with a^3 = 4a^2 - 5a + 1. Here a and ub have equal weights in different cells.
def times_x(c):
    r,s,t=c
    return (t,r-5*t,s+4*t)

def multiply(c,d):
    xd=times_x(d)
    return tuple(sum(i*j for i,j in zip(c,col)) for col in zip(d,xd,times_x(xd)))

A=[(1,0,0),(0,1,0),(1,-3,1)]
B=[(1,0,0),(1,-1,0),(0,2,-1)]
other={k:multiply(A[i],B[j]) for k,(i,j) in cells.items()}
assert other['a']==other['L']
admissible=[]
for size in range(1,5):
    for row in combinations_with_replacement('abuvwLGZ',size):
        if tuple(map(sum,zip(*(other[t] for t in row))))==other['1']:
            admissible.append(''.join(row))
assert len(admissible)==14
plain=[r for r in admissible if set(r)<=set('abuv')]
assert plain==['ab','auv']
assert any(r.count('a')!=r.count('b') for r in plain)
assert all(r.count('a')==r.count('b')+r.count('v') for r in plain)
assert all(r.count('w')+r.count('G')<=1 for r in admissible)
at_two=[r for r in admissible if r.count('w')==1 and set(r)<=set('abuvw')]
assert at_two==['aauw'] and at_two[0].count('a')==2
print('Merged classes: 14 nonunit rows. The unique row at 2f in case I needs two a terms.')
