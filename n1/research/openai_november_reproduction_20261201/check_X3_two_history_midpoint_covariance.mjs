
const p=1000003,m=x=>(x%p+p)%p;
function pow(x,e){let y=1;while(e){if(e%2)y=m(y*x);x=m(x*x);e=Math.floor(e/2)}return y}
const inv=x=>{x=m(x);if(!x)throw Error('zero');return pow(x,p-2)};
const mul=(...xs)=>xs.reduce((a,b)=>m(a*b),1);
const sum=a=>a.reduce((s,v)=>m(s+v),0);
let count=0;function eq(a,b){if(m(a)!==m(b))throw Error('mismatch '+a+' '+b);count++}
for(let n=8;n<=24;n+=4)for(let u=1;u<=71;u++){
 const h=n/2,g=i=>+(i>=h),t=i=>i%3===0?-1:1;
 const lam=Array.from({length:n},(_,x)=>Array.from({length:n},(_,y)=>1+(u+(x+1)*(y+1))%23));
 const R=lam.map((r,x)=>r.map((v,y)=>(x+y+u)%3===0?-v:((x+y)%2===0?v:0)));
 const M=lam.map(sum),Z=sum(M),zi=inv(Z),A=[0,1].map(i=>sum(M.filter((_,j)=>g(j)===i)));
 const f=[0,1].map(i=>M.map((_,j)=>g(j)===i?t(j):0));
 const B=f.map(fi=>R.map((r,x)=>mul(sum(r.map((v,j)=>v*fi[j])),inv(M[x]))));
 const atoms=Array.from({length:n/2},(_,a)=>[2*a,2*a+1]);
 const Ma=atoms.map(xs=>sum(xs.map(x=>M[x])));
 const Q=atoms.map(xs=>f.map(fi=>sum(xs.flatMap(x=>R[x].map((v,j)=>v*fi[j])))));
 const C=f.map(fi=>R.map((r,x)=>r.map((v,y)=>mul(v,fi[y],inv(lam[x][y])))));
 for(let i=0;i<2;i++)for(let j=0;j<2;j++){
  let H=0,replica=0,single=0,miss=0,Hf=0,varwithin=0;
  for(let x=0;x<n;x++){
   H=m(H+mul(M[x],B[i][x],B[j][x]));
   for(let y=0;y<n;y++){
    single=m(single+mul(lam[x][y],C[i][x][y],C[j][x][y]));
    miss=m(miss+mul(lam[x][y],C[i][x][y]-B[i][x],C[j][x][y]-B[j][x]));
    for(let yy=0;yy<n;yy++)replica=m(replica+mul(R[x][y],R[x][yy],f[i][y],f[j][yy],inv(M[x])));
   }
  }
  for(let a=0;a<atoms.length;a++){
   const F=mul(Q[a][i],inv(Ma[a])),G=mul(Q[a][j],inv(Ma[a]));
   Hf=m(Hf+mul(F,G,Ma[a]));
   for(const x of atoms[a])varwithin=m(varwithin+mul(M[x],B[i][x]-F,B[j][x]-G));
  }
  eq(mul(H,zi),mul(replica,zi));eq(mul(H-Hf,zi),mul(varwithin,zi));eq(mul(single-H,zi),mul(miss,zi));
  const raw=sum(Ma.map((v,a)=>mul(Q[a][i],Q[a][j],inv(v))));
  eq(mul(Hf,Hf,inv(A[i]),inv(A[j])),mul(raw,raw,inv(A[i]),inv(A[j])));
 }
}
console.log('passed '+count+' exact raw thermal normalization, independent replicas and conditional covariance assertions');

// passed 5680 exact raw thermal normalization, independent replicas and conditional covariance assertions
