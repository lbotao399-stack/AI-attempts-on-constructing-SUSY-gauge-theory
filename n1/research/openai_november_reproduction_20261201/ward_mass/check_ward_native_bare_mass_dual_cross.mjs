function certifyPointJet(records){
 if(records.length!==3)throw Error("not a three-point centered check");
 const [c,l,r]=records,hInv=10n**65n,S=10n**120n;
 const [cn,cd]=c.mass.map(BigInt),[ln,ld]=l.mass.map(BigInt),[rn,rd]=r.mass.map(BigInt);
 if(cn*ld*hInv-ln*cd*hInv!==cd*ld || rn*cd*hInv-cn*rd*hInv!==rd*cd)throw Error("not exact h-symmetric points");
 const b=4n*S/10n**24n;
 const scale=2n;
 const cert=c.jet.map((I,k)=>{
   const [x,y]=I.map(BigInt);
   const [a,d]=l.raw[k].map(BigInt),[e,f]=r.raw[k].map(BigInt);
   const low=(e-d)*hInv-b,hi=(f-a)*hInv+b;
   if(scale*y<low||scale*x>hi)throw Error("bare mass dual and rigorous centered quotient do not overlap");
   return {center:I,independentSecantWithRemainderTwice:[low.toString(),hi.toString()]};
 });
 return {checks:7,cert};
}
function overlap(a,b){if(a.raw.length!==7||b.raw.length!==7)throw Error("wrong physical row packet");
 for(let i=0;i<7;i++){const[x,y]=a.raw[i].map(BigInt),[s,t]=b.raw[i].map(BigInt);if(x>t||y<s)throw Error("actual native case readouts do not overlap");}
 return 7;
}

import {readFileSync} from 'node:fs';
const p=JSON.parse(readFileSync(process.argv[2],'utf8'));
const q=certifyPointJet(p.point);
console.log(JSON.stringify({pointChecks:q.checks,nativeFullCaseOverlapChecks:overlap(p.tridiagZero,p.regularZero)+overlap(p.fullCaseJet,p.fullCaseOrdinary)}));
