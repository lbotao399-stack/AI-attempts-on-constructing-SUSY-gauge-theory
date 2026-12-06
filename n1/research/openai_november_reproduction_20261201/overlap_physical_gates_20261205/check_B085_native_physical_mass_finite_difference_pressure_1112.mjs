// Exact algebra replay only, not an estimate of the physical gauge integral.
let count=0;
const ok=x=>{if(!x)throw Error("check "+count);count++};
const P0=1009n;
const mod=x=>(x%P0+P0)%P0;
const pow=(x,n)=>n===0n?1n:mod(pow(mod(x*x),n/2n)*(n%2n?x:1n));
const inv=x=>pow(mod(x),P0-2n), F=(x,y)=>mod(BigInt(x)*inv(BigInt(y)));
const I=[[1n,0n],[0n,1n]], tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const sum=(A,B)=>A.map((r,i)=>r.map((v,j)=>mod(v+B[i][j])));
const sc=(A,a)=>A.map(r=>r.map(v=>mod(v*a)));
const prod=(A,B)=>A.map(r=>B[0].map((_,j)=>mod(r.reduce((s,v,i)=>s+v*B[i][j],0n))));
const adj=A=>prod(tr(A),A), equal=(A,B)=>A.flat().every((x,i)=>x===B.flat()[i]);
for(let t=1;t<17;t++)for(let u=0;u<13;u++){
 const d=inv(1n+BigInt(t*t)), cs=mod((1n-BigInt(t*t))*d), sn=mod(2n*BigInt(t)*d);
 const D=sc(sum(I,[[cs,mod(-sn)],[sn,cs]]),F(1,2));
 const P=sc([[1n,BigInt(u)],[BigInt(u),BigInt(u*u)]],inv(1n+BigInt(u*u)));
 ok(equal(P,prod(P,P)));ok(equal(adj(D),sc(sum(D,tr(D)),F(1,2))));
 for(let j=1;j<10;j++)for(let z=1;z<6;z++){
  const m=F(j,32),h=F(z,16),A=sum(D,sc(P,h)),Am=sum(sum(sc(D,1n-m),sc(I,m)),sc(P,h));
  const Y=sum(sc(adj(A),1n-m*m),sc(I,m*m));
  const R=sum(sc(sum(prod(tr(D),P),prod(P,D)),-h*m*(1n-m)),sc(P,2n*m*h+m*m*h*h));
  ok(equal(adj(Am),sum(Y,R)));
 }
}
const bin=(n,k)=>{let p=1n;for(let j=1;j<=k;j++)p=p*BigInt(n-j+1)/BigInt(j);return p;};
for(let k=2;k<=10;k++){
 let coeff=0n;
 for(let j=1;j<=k;j++)coeff+=(j%2?1n:-1n)*bin(k,j);
 ok(coeff===1n);
 for(let d=1;d<=k;d++){
  let x=0n;for(let j=1;j<=k;j++)x+=(j%2?1n:-1n)*bin(k,j)*BigInt(j)**BigInt(d);
  let fac=1n;for(let i=1;i<=k;i++)fac*=BigInt(i);
  ok(x===(d<k?0n:((k%2?1n:-1n)*fac)));
 }
 for(let a=1n;a<=7n;a++)for(let b=1n;b<=7n;b++){
  let n=1n,d=1n;
  for(let j=1;j<=k;j++){
   const p=(b+BigInt(j)*a)**bin(k,j),q=b**bin(k,j);
   if(j%2){n*=p;d*=q;}else{n*=q;d*=p;}
  }
  ok(n>d);
 }
}
console.log(count+" exact noncommuting mass-matrix and finite-difference checks");
