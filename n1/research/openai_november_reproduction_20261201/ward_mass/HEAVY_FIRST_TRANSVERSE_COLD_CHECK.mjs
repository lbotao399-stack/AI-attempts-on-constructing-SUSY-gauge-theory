// Pass the five runner output JSON records wrapped in one array.
import fs from 'node:fs'; const A=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));

const S=BigInt(A[0].scale), n=6;
const W=(j,i)=>{const x=A[j].three[i].map(BigInt);if(x[0]!==x[1])throw Error("not exact point");return x[0]};
const r0=[81n,0n,-81n,0n,0n,0n];
const r1=[12717n,-1944n,-12717n,7128n,6912n,-3456n]; // denominator 512*24
let checks=0;
for(let i=0;i<n;i++){
 if(W(0,i)*512n!==S*r0[i])throw Error("cold axis");
 const d=8n*W(1,i)-8n*W(2,i)-W(3,i)+W(4,i);
 if(d*512n*24n!==12n*S*r1[i])throw Error("cold derivative");
 checks+=2;
}
const P=2n*(r0[1]*r1[2]+r1[1]*r0[2]-r0[0]*r1[3]-r1[0]*r0[3]);
const D=-2n*(r0[4]*r1[1]+r1[4]*r0[1]+r0[5]*r1[0]+r1[5]*r0[0]);
if(P>=0n||D<=0n||2n*P!==-3n*D)throw Error("cold wedge ratio");
checks+=3;

console.log(checks);

