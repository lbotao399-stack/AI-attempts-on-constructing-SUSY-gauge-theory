// Exact separated temporal pairing and Lagrange extrapolation used in radial proof.
let count=0;
for(let N=18;N<=306;N+=6){
 let occupied=new Set();
 for(let t=4;t<N-4;t+=6){
  let p=t+1;if(t%3===0||p>=N||occupied.has(t)||occupied.has(p))throw Error("time pairing");
  occupied.add(t);occupied.add(p);count++;
 }
 if(occupied.size%2)throw Error("pair count");
}
const P=65537n, m=x=>(x%P+P)%P;
const pow=(x,n)=>{let y=1n;for(;n;n>>=1n,x=m(x*x))if(n&1n)y=m(y*x);return y};const inv=x=>pow(m(x),P-2n);
for(let d=0;d<=41;d++){
 const pts=Array.from({length:d+1},(_,j)=>m(BigInt(d+1+j)*inv(BigInt(2*d+2))));
 const ell=pts.map((x,i)=>pts.reduce((z,y,j)=>i===j?z:m(z*(-y)*inv(x-y)),1n));
 for(let k=0;k<=d;k++){
  const at0=m(pts.reduce((s,x,i)=>s+ell[i]*pow(x,BigInt(k)),0n));
  if(at0!==(k===0?1n:0n))throw Error("radial Lagrange stencil");count++;
 }
}
console.log(count+" exact temporal pairing and radial interpolation identities");
