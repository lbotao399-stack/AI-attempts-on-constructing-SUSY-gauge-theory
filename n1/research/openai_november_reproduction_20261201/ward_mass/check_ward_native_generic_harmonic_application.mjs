import assert from 'node:assert/strict';
let tests=0;
const eq=(x,y)=>{assert.deepStrictEqual(x,y);tests++};
const z=n=>Array(n).fill(0n);
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n);
const mm=(A,B)=>A.map(r=>B[0].map((_,j)=>dot(r,B.map(w=>w[j]))));
const mul=(a,b)=>{
 const la=a.length,lb=b.length,out=z(la+lb-1);
 for(let i=0;i<la;i++)for(let j=0;j<lb;j++)out[i+j]+=a[i]*b[j];
 return out;
};
const pow=(x,n)=>{let s=[1n];for(let j=0;j<n;j++)s=mul(s,x);return s;};
const U=(g,k)=>Array.from({length:k+1},(_,r)=>mul(pow(g[0],k-r),pow(g[1],r)));
const fs=[[[1n,0n],[0n,1n]],[[3n,4n],[-4n,3n]],[[5n,12n],[-12n,5n]],[[0n,1n],[-1n,0n]],[[2n,3n],[1n,2n]],[[1n,-2n],[4n,1n]]];
for(let k=0;k<=25;k++){
 const ds=fs.map(g=>U(g,k));
 for(let s=0;s<fs.length;s++)for(let t=0;t<fs.length;t++){
  eq(U(mm(fs[s],fs[t]),k),mm(ds[s],ds[t]));
  const h=[[2n,1n],[3n,2n]];
  eq(U(mm(mm(fs[s],h),fs[t]),k),mm(ds[s],mm(U(h,k),ds[t])));
 }
 for(let m=-k;m<=k;m++){
  let n=0;
  for(let i=0;i<=k;i++)for(let j=0;j<=k;j++)if(i-j===m)n++;
  eq(n,k+1-Math.abs(m));
 }
 eq(Array.from({length:k+1},(_,l)=>2*l+1).reduce((a,b)=>a+b),(k+1)**2);
}
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const q=(a,b)=>{const d=gcd(a,b);return [a/d,b/d];};
const f=[1n,2n,4n,3n,6n], S=f.reduce((a,b)=>a+b);
for(let t=1n;t<=14n;t++)for(let u=1n;u<=11n;u++){
 const env=f.map((x,i)=>x+(BigInt(i)*t)%u+t+u), E=env.reduce((a,b)=>a+b);
 for(let k=0;k<f.length;k++){
  const proposal=q(env[k],E), accept=q(f[k],env[k]);
  eq(q(proposal[0]*accept[0],proposal[1]*accept[1]),q(f[k],E));
  eq(q(proposal[0]*accept[0]*E,proposal[1]*accept[1]*S),q(f[k],S));
 }
}
console.log(tests+' exact harmonic and adaptive-envelope checks');
