import assert from 'node:assert/strict';
const I=[[1n,0n],[0n,1n]], mul=(a,b)=>a.map(r=>[0,1].map(j=>r[0]*b[0][j]+r[1]*b[1][j]));
const inv=a=>{const D=a[0][0]*a[1][1]-a[1][0]*a[0][1];assert.ok(D===1n||D===-1n);return [[a[1][1]/D,-a[0][1]/D],[-a[1][0]/D,a[0][0]/D]];};
const Fs=[I,[[1n,1n],[0n,1n]],[[1n,0n],[-2n,1n]],[[2n,1n],[3n,2n]]];
let n=0;
for(let i=0;i<64;i++)for(let j=0;j<64;j++){
 const A=[Fs[i%4],Fs[(i>>2)%4],Fs[i>>4]],B=[Fs[j%4],Fs[(j>>2)%4],Fs[j>>4]];
 let Hr=I,Hn=I,R=I;
 for(let k=2;k>=0;k--){
  const G=mul(B[k],inv(A[k]));
  R=mul(R,mul(mul(Hr,G),inv(Hr)));
  Hr=mul(Hr,A[k]);Hn=mul(Hn,B[k]);
  assert.deepEqual(R,mul(Hn,inv(Hr)));n++;
 }
}
// u=b0*d, v_i=(1-cos k_i)*d; evaluate all free formulas rationally.
const d=8n;
for(let u=4n;u<=12n;u++)for(let x=0n;x<=16n;x++)for(let y=0n;y<=16n;y++)for(let z=0n;z<=16n;z++){
 const v=x+y+z;
 const w2=x*x+y*y+z*z;
 assert.ok(3n*w2>=v*v);
 const numer=(u+v)**2n+d*d+2n*d*v-w2;
 assert.ok(numer*(u+6n*d)<=((u+6n*d)**2n+d*d)*(u+v));
 assert.ok(3n*(u*u+2n*u*d-d*d)+4n*u*v+2n*v*v>0n);
 n+=3;
}
console.log(n+" exact checks");
