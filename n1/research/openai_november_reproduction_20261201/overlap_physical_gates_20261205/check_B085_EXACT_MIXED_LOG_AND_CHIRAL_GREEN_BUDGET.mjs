import assert from "node:assert/strict";
const p=1009,v=x=>(x%p+p)%p, inv=x=>{let r=1;for(let b=v(x),e=p-2;e;e>>=1,b=v(b*b))if(e&1)r=v(r*b);if(!v(x))throw Error("division by zero");return r;};
const M=(n,f)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>v(f(i,j))));
const sm=(a,b,k=1)=>M(a.length,(i,j)=>a[i][j]+k*b[i][j]);
const mm=(a,b)=>M(a.length,(i,j)=>a[i].reduce((s,x,t)=>s+x*b[t][j],0));
const trace=a=>v(a.reduce((s,row,i)=>s+row[i],0));
const eye=n=>M(n,(i,j)=>i===j?1:0), diag=d=>M(d.length,(i,j)=>i===j?d[i]:0);
const mi=A=>{
 const n=A.length,Y=A.map((r,i)=>r.concat(eye(n)[i]));
 for(let i=0;i<n;i++) {
  let j=Y.findIndex((r,k)=>k>=i&&r[i]);if(j<0)return null;
  [Y[i],Y[j]]=[Y[j],Y[i]]; const c=inv(Y[i][i]);Y[i]=Y[i].map(x=>v(x*c));
  for(let k=0;k<n;k++)if(k!==i){const t=Y[k][i];Y[k]=Y[k].map((x,l)=>v(x-t*Y[i][l]));}
 }
 return Y.map(r=>r.slice(n));
};
const S2=(a,b)=>[v(a[0]*b[0]),v(a[0]*b[1]+a[1]*b[0]),v(a[0]*b[2]+a[2]*b[0]),v(a[0]*b[3]+a[3]*b[0]+a[1]*b[2]+a[2]*b[1])];
const pf=a=>{
 if(a.length===0)return [1,0,0,0];
 let z=[0,0,0,0];
 for(let j=1;j<a.length;j++){
  if(!a[0][j].some(Boolean))continue;
  const cc=a.filter((_,i)=>i!==0&&i!==j).map(r=>r.filter((_,l)=>l!==0&&l!==j));
  const u=S2(a[0][j],pf(cc));z=z.map((x,i)=>v(x+(j%2?1:-1)*u[i]));
 }
 return z;
};
let counts=0;
for(let a=1;a<=61;a++)for(let b=1;b<=19;b++){
 const n=6,I=eye(n),C=M(n,(i,j)=>(i>>1)===(j>>1)&&i!==j?(i%2===0?1:-1):0);
 const A=diag([a,a,b,b,a+b,a+b]);
 for(let i=0;i<n/2;i++)for(let j=i+1;j<n/2;j++){
  const x=v(a*i+b*j+3),y=v(a*j-b*i+6),B=[[x,y],[y,-x]];
  for(let u=0;u<2;u++)for(let t=0;t<2;t++){A[2*i+u][2*j+t]=v(B[u][t]);A[2*j+t][2*i+u]=v(-B[u][t]);}
 }
 const X=mi(A);if(!X)continue;
 const f=diag([a,a,b+a,b+a,b+3,b+3]),g=diag([a+b,a+b,a*a,a*a,b*b,b*b]);
 const fg=mm(f,g),T=sm(X,I,-1),h=inv(2),q=inv(4);
 const Bf=sm(f,sm(mm(f,A),mm(A,f)),-h),
       Bg=sm(g,sm(mm(g,A),mm(A,g)),-h);
 const comm=sm(mm(g,A),mm(A,g),-1);
 const K=sm(M(n,()=>0),sm(mm(f,comm),mm(comm,f),-1),-q);
 const ks=[A,Bf,Bg,K].map(z=>mm(C,z)), js=ks[0].map((r,i)=>r.map((_,j)=>ks.map(z=>z[i][j])));
 const P=pf(js), obs1=v(P[1]*inv(P[0])),obs2=v(P[2]*inv(P[0]));
 assert.equal(obs1,v(h*trace(mm(f,T))));counts++;
 assert.equal(obs2,v(h*trace(mm(g,T))));counts++;
 assert.equal(v(P[3]*inv(P[0])-obs1*obs2),v(-h*trace(mm(mm(mm(T,f),T),g))));counts++;
 assert.equal(v(P[3]*inv(P[0])-obs1*obs2),v(h*(-trace(fg)+2*trace(mm(X,fg))-trace(mm(mm(mm(X,f),X),g)))));counts++;
}
console.log(counts+" exact mixed raw-Pfaffian and log/contact checks modulo 1009");
