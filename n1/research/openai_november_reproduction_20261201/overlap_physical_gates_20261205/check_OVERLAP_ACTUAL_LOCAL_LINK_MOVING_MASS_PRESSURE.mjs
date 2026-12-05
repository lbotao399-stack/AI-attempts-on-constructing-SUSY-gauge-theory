const p=1009,N=10,mod=a=>((a%p)+p)%p;
const Z=()=>Array.from({length:N},()=>Array(N).fill(0)),I=()=>Z().map((r,i)=>r.map((_,j)=>+(i===j)));
const add=(A,B,t=1)=>A.map((r,i)=>r.map((v,j)=>mod(v+t*B[i][j])));
const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>mod(r.reduce((s,v,h)=>s+v*B[h][j],0))));
const inv=a=>{let r=1;for(let t=p-2;t;t>>=1,a=mod(a*a))if(t&1)r=mod(r*a);return r;};
const rank=A=>{A=A.map(a=>a.slice());let r=0;for(let j=0;j<A[0].length&&r<A.length;j++){const t=A.findIndex((a,i)=>i>=r&&a[j]);if(t<0)continue;[A[r],A[t]]=[A[t],A[r]];const s=inv(A[r][j]);for(let i=r+1;i<A.length;i++)if(A[i][j]){const x=mod(s*A[i][j]);for(let k=j;k<A[i].length;k++)A[i][k]=mod(A[i][k]-x*A[r][k]);}r++;}return r;};
let checks=0;const ok=x=>{if(!x)throw Error("exact fixture "+checks);++checks;};
for(let s=1;s<41;s++)for(let r=1;r<=3;r++){
  let H=Z().map((a,i)=>a.map((_,j)=>mod((i+j+1)**2*(s+1)+((i+1)*(j+1))**2*s+(i===j?s**3:0))));
  let E=Z();for(let k=0;k<r;k++){let v=Array.from({length:N},(_,i)=>mod((i+k+1)**(k+1)+(s*k+1)*(i+1)));E=add(E,v.map(x=>v.map(y=>mod(x*y))));}
  const B=add(H,E,-1);
  ok(rank(E)<=r);
  let A1=I(),A2=I(),K=Array.from({length:N},()=>[]),P=Z();
  for(let d=1;d<=7;d++){
    const Knext=mul(A1,E);
    K=K.map((row,i)=>row.concat(Knext[i]));
    A1=mul(A1,H);A2=mul(A2,B);
    const differ=add(A1,A2,-1);P=add(P,differ,d*s+1);
    ok(rank(K)<=d*r);
    ok(rank(K.map((row,i)=>row.concat(differ[i])))===rank(K));
    ok(rank(K.map((row,i)=>row.concat(P[i])))===rank(K));
  }
}
for(let x=2n;x<=15n;x++)for(let l=1n;l<=40n;l++)for(let u=41n;u<=110n;u++)if(u<=x*x*l){
  const a=40n; // min & max likelihood l/a and u/a, unit mean
  ok((u-a)*(a-l)*(x+1n)<=(x-1n)*a*(u-l)); // TV <= (x-1)/(x+1)
  ok(4n*x*x*(u-a)*(a-l)<=a*a*(x*x-1n)**2n); // chi² upper
}
console.log(checks+" exact ordered Krylov and conditional likelihood extremum checks");
