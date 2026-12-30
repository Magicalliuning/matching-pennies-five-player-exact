"""Rebuild the separate search in a temporary directory."""
import tempfile,sys,shutil,subprocess,csv
from pathlib import Path
n=9
title="Nine"
src=Path(__file__).resolve().parent
work=Path(tempfile.mkdtemp(prefix="dice-list-"))
d=work/'scan/inputs'
d.mkdir(parents=True)
print('Staging in',work)
for name in ['atlas','cover']:
 subprocess.run(['g++','-std=c++20','-O3',str(src/(name+'.cpp')),'-o',name],cwd=d,check=True)
 subprocess.run(['./'+name,str(n)]+([str(27000 if n==9 else 13000),'4']if name=='cover'else ['7']if n==10 else []),cwd=d,check=True)
with (src.parent/'candidates.csv').open()as f:
 rows=list(csv.reader(f))[1:]
ref=(d/('atlas9.txt'if n==9 else'atlasB10.txt')).read_text().splitlines()
choices=(d/f'cover{n}.txt').read_text().splitlines()
initial=[i for i,t in enumerate(choices)if '*' not in t][:200]
assert len(rows)==len(ref)==len(choices)
for j,line in enumerate(ref):
 assert line.split()==rows[j][:-1],j
 assert rows[j][-1]==('earlier' if j in initial else 'none' if '*' in choices[j] else 'split' if '.merge' in choices[j] else 'shared')
for f in ['groupcert.py','generate.py','print_checks.py']:
 dst=work/'scan'/f if f=='groupcert.py'else work/f
 shutil.copyfile(src/f,dst)
 subprocess.run([sys.executable,'-B',str(dst),str(n)],cwd=work,check=True)
mods=(work/f'part{n}-modules').read_text().split()+['Check'+title+'List']
for m in mods:
 f=m+'.lean'
 if (work/f).read_bytes()!=(src.parent/f).read_bytes():raise ValueError(f)
print('Verified CSV and',len(mods),'generated modules byte for byte')
