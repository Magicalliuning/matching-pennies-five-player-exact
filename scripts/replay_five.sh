#!/usr/bin/env bash
# Use only in an isolated independent review directory on Linux.
# structure regenerates the finite coverage and checks recorded log links.
# full also recompiles and replays the dyadic searches. Files are never overwritten.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
mode=${1:-structure}
[[ "$mode" == structure || "$mode" == full ]] || exit 2
exec 8> .replay-five.lock
nice -n 19 flock -n 8 || exit 11
check_run(){
    local mem
    read -r _ mem _ < <(nice -n 19 grep '^MemAvailable:' /proc/meminfo)
    ((mem>=12582912)) || { echo 'MemAvailable < 12 GiB' >&2; return 12; }
    nice -n 19 "$@"
}
w=$(check_run mktemp -d ./check5.XXXXXXXX)
export TMPDIR="$PWD/${w#./}"
printf 'Fresh transcript in %s\n' "$w"
py5(){ check_run python3 "$@"; }
same5(){ check_run cmp "$1" "$w/${2:-$1}"; }
build5(){
    check_run "${CLANG:-clang}" -O3 -std=c17 "-march=${ARCH:-znver4}" -mprefer-vector-width=512 "$1.c" -o "$w/$1"
}
run5(){ local f=$1; shift; check_run "$w/$f" "$@"; }
# Small graph families are rebuilt directly by the audit scripts.
for n in 7 8; do
    py5 audit_boxes.py "$n" > "$w/audit$n.log"
    same5 "audit$n.log"
done
py5 audit9.py > "$w/audit9.log"
same5 audit9.log
py5 families10.py 0 > "$w/allgroups.txt"
same5 allgroups.txt
py5 famgen.py > "$w/shapes.txt"
check_run cat small.txt free4.txt q28.txt last8.txt > "$w/partition.txt"
check_run cmp "$w/shapes.txt" "$w/partition.txt"
# The original open row must be preserved, extracted and replaced exactly once.
if [[ "$mode" == structure ]]; then
    for x in holes deep retry; do check_run cp "origp.$x" "$w/origp.$x"; done
fi
if [[ "$mode" == full ]]; then
    for f in station vector fam farch exactfast forcex forceq refine refinez; do build5 "$f"; done
    run5 station 100000 48 1 < s7.txt > "$w/station1.log"
    same5 station1.log
    run5 station 200000 50 1 < s8.txt > "$w/station2.log"
    same5 station2.log
    run5 vector 5000000 26 < s9.txt > "$w/station9.log"
    same5 station9.log
    run5 fam 5000000 8 0 10 0 < small.txt > "$w/tiny.log"
    same5 tiny.log
    for f in free4 q28 last8; do
        tool=exactfast
        tune=4
        case "$f" in
            free4) tool=farch; limit=50000000 ;;
            q28) limit=20000000 ;;
            last8) limit=30000000; tune=1 ;;
        esac
        run5 "$tool" "$limit" 8 0 10 0 "$w/$f.holes" < "$f.txt" > "$w/$f.log"
        same5 "$f.log"; same5 "$f.holes"
        py5 make_refin.py trivial.txt "$w/$f.holes" > "$w/$f.in"
        run5 refine 100000 "$tune" < "$w/$f.in" > "$w/$f.deep"
        same5 "$f.deep"
    done
    for f in origp ztail forcedC forcedB forcedA; do
        pre=forceq; post=refinez
        if [[ "$f" == origp ]]; then pre=forcex; post=refine; fi
        run5 "$pre" 30000000 8 0 10 0 "$w/$f.holes" < "$f.txt" > "$w/$f.log"
        same5 "$f.log"; same5 "$f.holes"
        py5 make_refin.py "$w/allgroups.txt" "$w/$f.holes" > "$w/$f.in"
        if [[ "$f" != origp ]]; then same5 "$f.in"; fi
        run5 "$post" 100000 1 < "$w/$f.in" > "$w/$f.deep"
        same5 "$f.deep"
    done
fi
py5 rescue.py "$w/origp" split
same5 origp.indices; same5 origp.fixholes
py5 make_refin.py "$w/allgroups.txt" "$w/origp.fixholes" > "$w/origp.retryin"
same5 origp.retryin
if [[ "$mode" == full ]]; then
    run5 refinez 1000000 1 < "$w/origp.retryin" > "$w/origp.retry"
    same5 origp.retry
fi
py5 rescue.py "$w/origp" join
same5 origp.linked
py5 auditplus.py --complete origp ztail forcedC forcedB forcedA > "$w/K5.audit"
same5 K5.audit
check_run cat "$w/audit7.log" "$w/audit8.log" "$w/audit9.log" "$w/K5.audit"
printf 'Completed %s check. Only full mode replays branch inequalities.\n' "$mode"
