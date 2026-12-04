import assert from 'node:assert/strict';
let cases=0;
const ck=x=>{assert(x);cases++};
const times=(n,l)=>Array.from({length:1+Math.floor((n-3)/l)},(_,i)=>2+i*l);
for(let n=6;n<=63;n+=3){
 const axis=Array.from({length:Math.floor(n/2)},(_,i)=>2*i);
 const used=new Set();
 for(const x of axis)for(const y of axis)for(let z=0;z<n;z++){
  const face=[[1,x,y,z],[2,(x+1)%n,y,z],[1,x,(y+1)%n,z],[2,x,y,z]];
  for(const edge of face){const k=edge.join(',');ck(!used.has(k));used.add(k);}
 }
 ck(used.size===4*n*axis.length**2);
 for(let l=3;l<=2*n;l+=3){
  const t=times(n,l);
  ck(t.length===1+Math.floor((n-3)/l));
  ck(t.every(k=>k>=0&&k<n&&k%3===2));
  ck(t.every((k,i)=>i===0||k-t[i-1]>=l));
 }
}
ck(6n**4n>2n*5n**4n);
ck(23n*6n*80n===69n*32n*5n);
ck(1n+2n+2n>4n);
// e² ≤ first five series coefficients + first omitted term/(1−1/3).
// first five sum to 7; first omitted is 4/15; subsequent ratios at most 1/3.
ck(7n*15n*2n+4n*3n<8n*15n*2n);
ck(48n+4n*4n+6n*6n<3n*256n/4n);
// Check pointwise rational chord at representative rational roots x=k/8.
for(let k=0n;k<=16n;k++)ck((64n-3n*k)**8n*2n**k>=64n**8n);
// Rational, signed projected-event examples. Integer weights under equal-count proposal.
for(let d=2n;d<=23n;d++)for(let e=1n;e<=d;e++)for(let a=-13n;a<=13n;a++)for(let b=-13n;b<=13n;b++){
 const val=e*(a*a)+(d-e)*(b*b);
 const signed=e*a;
 ck(e*val>=signed*signed);
}
console.log(cases+' exact lattice packing, constants and signed likelihood comparisons');
