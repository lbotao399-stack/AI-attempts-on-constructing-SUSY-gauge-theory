set -eu
D=ifleft74-cycle5/product
A=ifleft74-loop2/product
export VECLIB_MAXIMUM_THREADS=1
for n in 145 151; do
 f=native48_orbit_shell_sixth_4ax_input_$n.txt
 "$A/run" "$f" ifleft74/t41.txt "ifleft74-cycle5/raw$n.csv" > "$D/a$n.csv" 2> "$D/run$n.log"
done
"$A/cross" "$D/a145.csv" "$D/a151.csv" > "$D/cross.csv" 2> "$D/cross-shared.log"
f=native48_orbit_shell_sixth_4ax_input_145.txt
b=ifleft74-cycle5/raw145.csv
ifleft74-p1radial/wide "$f" ifleft74/t41.txt "$b" 0 -1 > "$D/low.csv"
ifleft74-p2bivar/run "$f" ifleft74/t41.txt "$b" 0 > "$D/high.csv"
ifleft74-cycle3/product/mid-join "$f" ifleft74/t41.txt "$b" 0 -3 5 > "$D/mid.csv"
python3 "$D/cross.py" > "$D/cross.log"
for s in 0 1; do
 "$A/panel" "$D/a145.csv" "$A/den.txt" "$s" 3 > "$D/gate$s.log"
 "$A/panel" "$D/a151.csv" "$A/den.txt" "$s" 3 > "$D/gate151-$s.log"
done
python3 "$D/finish.py" > "$D/verified.json"
