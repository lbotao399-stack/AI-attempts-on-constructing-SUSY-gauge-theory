// Node exact replay: hard-coarse Cartan extension, staple geometry, and rational midpoint signs.
let checks=0;const ck=v=>{if(!v)throw Error("assertion "+checks);checks++};
const range=n=>Array.from({length:n},(_,i)=>i);
for(const N of [6,9,12,18])for(const L of [9,11,12]){
 const r=4,c=[1,1,0],shift=(z,j,s)=>z.map((a,i)=>(a+(j===i?s:0)+N)%N);
 const dist=(x,y)=>x.reduce((z,a,i)=>z+Math.min(Math.abs(a-y[i]),N-Math.abs(a-y[i])),0);
 const roots=range(N/3).flatMap(i=>range(N/3).flatMap(j=>range(N/3).map(k=>[3*i,3*j,3*k])));
 const pin=[[c,r],[shift(c,0,1),r+L],[shift(c,0,-1),r-L]];
 for(let j=1;j<3;j++)for(const d of [-1,1])pin.push([shift(c,j,d),r]);
 const S=[...roots.map(z=>[z,0]),...pin];
 const A=z=>S.reduce((a,[s,v])=>Math.min(a,v+L*dist(z,s)),Infinity);
 for(const [x,v] of S)ck(A(x)===v);
 // Check each actual transverse plaquette and forest/coarse-root reference.
 const grid=range(N).flatMap(i=>range(N).flatMap(j=>range(N).map(k=>[i,j,k])));
 const value=new Map(grid.map(z=>[z.join(),A(z)]));
 for(const z of grid){
   const a=value.get(z.join());if(z.every(x=>x%3===0))ck(a===0);
   for(let j=0;j<3;j++)ck(Math.abs(a-value.get(shift(z,j,1).join()))<=L);
 }
 ck(A(shift(c,0,1))-A(c)===L&&A(c)-A(shift(c,0,-1))===L);
 for(const s of [-1,1])for(const [z,v] of pin)if(z.join()!==c.join()&&dist(z,c)===1&&z[0]===c[0])ck(v===r);
}
// Exact rational quaternion cosine of angle R=2 atan(1/240).
const a=57599n,b=480n,c=57601n;ck(a*a+b*b===c*c);
for(let j=10n;j<300n;j++){
 const d=j*j+1n, tilt=j*j-1n;
 const top=a*a*d-b*b*tilt, bot=c*c*d;
 // New separation strictly smaller than 2R: cos separation >cos 2R.
 ck(top>(a*a-b*b)*d&&top<bot);
 // Square of midpoint dot with each private center exceeds cos²R.
 ck((bot+top)*c*c>2n*a*a*bot);
 // Square of midpoint real coordinate exceeds cos²(R/2).
 ck(4n*a*a*bot>(bot+top)*c*(c+a));
}
// For shrinking old lens, cos R / cos(R-epsilon) increases toward 1.
for(let k=241n;k<400n;k++){
 const u=k*k-1n,v=k*k+1n;
 ck(u*c>a*v&&u<v);
 // radius cosine strictly between cos R and one
 ck(a*v*c>a*u*c&&a*v<u*c);
}
console.log(checks + ' exact assertions passed');
