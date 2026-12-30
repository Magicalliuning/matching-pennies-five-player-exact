"""Independent certificate generation. Lean verification does not import these scripts."""
from pathlib import Path
import tempfile,shutil,subprocess,sys
loc=Path(__file__).resolve().parent
package=loc.parent
mp=package.parent
d=Path(tempfile.mkdtemp(prefix="paired-masks-"))
print("Staging in",d)
files=d/"scan/inputs"
files.mkdir(parents=True)
for f in loc.glob("*.py"):shutil.copyfile(f,d/f.name)
for f in ["rewiring/RoutesAll.lean","shift-test/ShiftAll.lean","cell-pairs/CellAll.lean",
          "cell-pairs/cell-list.csv","eight-kernel/EightInclusion.lean"]:
 shutil.copyfile(mp/f,d/Path(f).name)
subprocess.run(["g++","-std=c++20","-O3",str(mp/"rewiring/catalog/gates.cpp"),"-o","gates"],cwd=files,check=True)
subprocess.run(["./gates"],cwd=files,check=True)
for f in ["verify_colours","verify_label","gen_routes","build_bucket","split_routes"]:
 subprocess.run([sys.executable,"-B",f+".py"],cwd=d,check=True)
names=(d/"route-modules").read_text().split()
rebuilt=[n for n in names if (d/(n+".lean")).exists()]
assert len(rebuilt)==61
for n in rebuilt:
 f=n+".lean"
 if (d/f).read_bytes()!=(package/f).read_bytes():raise ValueError(f)
print("Verified all",len(rebuilt),"generated Lean modules byte for byte")
