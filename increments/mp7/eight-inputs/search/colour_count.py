from itertools import product,combinations
from functools import lru_cache
from collections import Counter
from pathlib import Path
import re,math
s=(Path(__file__).parent/"EightInclusion.lean").read_text()
masks={0:[0,1],1:[2],2:[8,14]}
for n in (3,4):masks[n]=list(map(int,re.search(r'def sorted'+str(n)+r' : List ℕ := \[([^\]]+)\]',s)[1].split(',')))
def edges(name):
 return [e for e in combinations(range(5),2) if e not in ((0,1),(0,2) if name=='path' else (2,3))]
