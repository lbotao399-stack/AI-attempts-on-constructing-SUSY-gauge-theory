"""Offline runner -> original CRC emitter -> analyzer contract with fake source records."""
import importlib.util,sys,tempfile
from pathlib import Path
from unittest.mock import patch
from types import SimpleNamespace
import numpy as np
import analyze_explicit_ward as analyzer

runner=Path(sys.argv[1]); frozen=Path(sys.argv[2])
sys.path.insert(0,str(frozen))
spec=importlib.util.spec_from_file_location("roster_runner",runner)
r=importlib.util.module_from_spec(spec);spec.loader.exec_module(r)
import markov
def fake_observation(u,geo,masses,origins,measurement=None):
    assert origins==(0,21,111,126)
    s=len(masses)
    out=np.tile([1., *([1.,0.,0.,1.,-1.,0.]*3)],(s,1))/s
    return 1000.,out,100.,0.
lines=[]
def capture(fd,line):assert fd==1;lines.append(line);return len(line)
def run():
    with patch.object(np.random,"default_rng",lambda _:SimpleNamespace(random=lambda:.9)),patch.object(markov.os,"write",capture),patch.multiple(r,observation=fake_observation,geometry=lambda *_:None,initial=lambda *_,**kw:np.zeros(1),sweep=lambda *_,**kw:None):
        for seed in range(920000,920004):
            r.main(["--masses=-7/8,-5/6,-13/16,-4/5,-3/4","--warmup","0","--steps","1","--seed",str(seed)])
run()
assert len(lines)==8
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/"mock-native-emitter.rows";p.write_bytes(b"".join(lines))
    j=analyzer.summarize(*analyzer.load([p]),1,1)
assert len(j["mass_results"])==5 and all(x["strata"]["balanced"]["D"]==1 for x in j["mass_results"])
print("PASS: 4 seeded fake lanes, 5 masses, original native CRC emitter, exact replay; no RNG/field operations.")

