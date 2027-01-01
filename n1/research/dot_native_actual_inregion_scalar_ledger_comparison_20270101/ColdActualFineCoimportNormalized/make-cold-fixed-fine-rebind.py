from pathlib import Path
import hashlib, json
files=[
"ActualPortFixedEvalOriginalPrefix432",
"ActualPortRootedEmuDressedOriginalNumerator432",
"ActualPortRootedEmuDressedOriginalEval432",
"ActualPortRootedEmuDressedPhysicalScaleEval432",
"ActualPortRootedDressedOriginalRootedRatio432",
"ActualPortTargetCFCDressedOriginalCorrelation432",
"ActualPortTargetCFCDressedAnchorAverage432",
]
new={k:k[:-3]+"FineRebind432" for k in files}
root=Path(".")
pins={}
for k in files:
    src=root/(k+".lean")
    original=src.read_text()
    pins[str(src)]=hashlib.sha256(src.read_bytes()).hexdigest()
    s=original
    if k==files[0]:
      native=root/"project/YM/CF/Fixed/Fine.lean"
      pins[str(native)]=hashlib.sha256(native.read_bytes()).hexdigest()
      decl="abbrev Test (N : Side) := Bkg (More N) → FC (Single N)"
      assert original.count(decl)==1 and native.read_text().count(decl)==1
      s=s.replace("import YM.CF.Scree.Locus\n","import YM.CF.Scree.Locus\nimport YM.CF.Fixed.Fine\n",1).replace(decl+"\n","",1)
      s=s.replace("Only original Test, functional, numerator, evalNormalized declarations,","Imported authentic original Test; original functional, numerator, evalNormalized declarations,")
    else:
      for before,after in new.items():
        s=s.replace("import "+before+"\n","import "+after+"\n")
      assert original.split("namespace Paper",1)[1]==s.split("namespace Paper",1)[1]
    (root/(new[k]+".lean")).write_text(s)
(root/"cold-fixed-fine-rebind-pins.json").write_text(json.dumps(pins,indent=2)+"\n")
