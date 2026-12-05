// Finite-algebra replay of the exact complex-unlift source polynomial.
// Integer coefficients modulo 65537; no gauge-integration or CT constants tested.
const mod=65537, rem=n=>((n%mod)+mod)%mod;
const pow=(a,n)=>{let x=1;for(;n;n>>=1,a=rem(a*a))if(n&1)x=rem(x*a);return x};
function pf(A){
  const b=A.map(x=>x.slice()), n=b.length;let v=1;
  for(let i=0;i<n;i+=2){
    let j=i+1;while(j<n&&b[i][j]===0)j++;
    if(j===n)return 0;
    if(j!==i+1){[b[j],b[i+1]]=[b[i+1],b[j]];for(const row of b)[row[j],row[i+1]]=[row[i+1],row[j]];v=rem(-v)}
    const pivot=b[i][i+1], inv=pow(pivot,mod-2);v=rem(v*pivot);
    for(let r=i+2;r<n;r++)for(let s=r+1;s<n;s++) {
      const x=rem(b[i][r]*b[i+1][s]-b[i][s]*b[i+1][r]);
      b[r][s]=rem(b[r][s]-x*inv); b[s][r]=rem(-b[r][s]);
    }
  }
  return v;
}
function raw(a,I){
  const sorted=new Set(I);if(sorted.size!==I.length)return 0;
  const J=a.map((_,j)=>j).filter(j=>!sorted.has(j));
  const perm=[...I,...J];let sg=1;
  for(let i=0;i<perm.length;i++)for(let j=i+1;j<perm.length;j++)if(perm[i]>perm[j])sg=-sg;
  return rem(sg*pf(J.map(i=>J.map(j=>a[i][j]))));
}
const same=(x,y,label)=>{if(x!==y)throw Error(label+": "+x+" != "+y);num++};
let num=0;
for(let sites=3;sites<=7;sites++)for(let trial=0;trial<15;trial++){
 const n=2*sites, A=Array.from({length:n},()=>Array(n).fill(0));
 const add=(B,i,j,x)=>{B[i][j]=rem(B[i][j]+x);B[j][i]=rem(B[j][i]-x)};
 for(let t=0;t<sites;t++) {
   add(A,2*t,2*t+1,1+((17*t+trial+2)%23));
   const u=(t+1)%sites, seam=u===0?-1:1;
   for(let a=0;a<2;a++)for(let b=0;b<2;b++)add(A,2*t+a,2*u+b,seam*(a+2*b+t+5*trial));
 }
 let m=Array.from({length:sites},(_,j)=>j).filter(j=>(j+trial)%3!==0).map(j=>[2*j,2*j+1,3*j+1]);
 const I=[0,n-1];if(trial%3===2)I.push(3,2);
 const deg=m.length;
 for(let z of [0,1,2,3,7,19,40]){
   const B=A.map(x=>x.slice());for(let [i,j,h] of m)add(B,i,j,-z*h);
   let expected=0;
   for(let t=0;t<(1<<deg);t++){
     const coords=[],coeff=[];
     for(let j=0;j<deg;j++)if((t>>j)&1){const [a,b,h]=m[j];coords.push(a,b);coeff.push(rem(-z*h))}
     expected=rem(expected+raw(A,[...I,...coords])*coeff.reduce((a,b)=>rem(a*b),1));
   }
   same(raw(B,I),expected,"complete finite source unlift");
 }
 // The degree bound also holds for every integer shift: its (deg+1)st finite difference is zero.
 for(let z0 of [0,4,11]){
   let row=[];
   for(let z=z0;z<=z0+deg+1;z++){
    const B=A.map(x=>x.slice());for(let [i,j,h] of m)add(B,i,j,-z*h);
    row.push(raw(B,I));
   }
   while(row.length>1)row=row.slice(1).map((x,i)=>rem(x-row[i]));
   same(row[0],0,"finite source degree");
 }
}
console.log(num+" exact source polynomial assertions");
