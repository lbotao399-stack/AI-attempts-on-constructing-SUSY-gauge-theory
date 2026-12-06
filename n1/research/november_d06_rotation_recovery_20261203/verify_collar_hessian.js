"use strict";
const ck=(b,m)=>{if(!b)throw Error(m)};
let den=0,alias=0,gauge=0,pairs=0;
for(let m=0n;m<=4n;m++)for(let a=0n;a<=4n;a++)for(let b=0n;b<=4n;b++)for(let c=0n;c<=4n;c++)for(let d=0n;d<=4n;d++){
 let W=a+b+c+d,S=a*b+a*c+a*d+b*c+b*d+c*d;
 ck((m+W)**2n+2n*W-a*a-b*b-c*c-d*d===m*m+2n*(1n+m)*W+2n*S,"Wilson singular square");den++;
}
const P=65537n,mod=x=>(x%P+P)%P;
const pow=(b,e)=>{let z=1n;for(;e;e>>=1n,b=mod(b*b))if(e&1n)z=mod(z*b);return z};
for(let N of [2,4,8,16,32]){
 const n=BigInt(N),root=pow(3n,(P-1n)/(2n*n));
 ck(pow(root,n)===P-1n&&pow(root,2n*n)===1n,"AP root");
 for(let k=-4*N;k<=4*N;k++){
  let v=BigInt((k%(2*N)+2*N)%(2*N)),s=0n;
  for(let j=0;j<N;j++)s=mod(s+pow(root,v*BigInt(2*j+1)));
  let target=k%N===0?(Math.abs(k/N)%2?mod(-n):n):0n;
  ck(s===target,"AP Fourier alias");alias++;
 }
}
const plus=(x,i,n)=>x.map((v,j)=>j===i?(v+1)%n:v);
const minus=(x,i,n)=>x.map((v,j)=>j===i?(v+n-1)%n:v);
const sq=x=>x*x;
for(let r=2;r<=5;r++){
 let n=2*r+5,mid=r+2,pts=[];
 for(let a=0;a<n;a++)for(let b=0;b<n;b++)for(let c=0;c<n;c++)for(let d=0;d<n;d++)pts.push([a,b,c,d]);
 const bump=i=>{let x=BigInt(i-mid),z=BigInt(r*r)-x*x;return z>0n?z**3n:0n};
 const psi=x=>x.reduce((s,v)=>s*bump(v),1n);
 const back=(f,x,i)=>f(x)-f(minus(x,i,n));
 const Y1=x=>back(psi,x,1),Y2=x=>-back(psi,x,0);
 let sum1=0n,sum2=0n;
 for(const x of pts){ck(back(Y1,x,0)+back(Y2,x,1)===0n,"discrete divergence curl");sum1+=sq(Y1(x));sum2+=sq(Y2(x));}
 ck(sum1===sum2&&sum2>0n,"equal component norms");
 for(let seed=1;seed<=7;seed++){
  const phi=x=>x.every(v=>Math.abs(v-mid)<r)?BigInt((seed+x[0]*x[1]+3*x[2]+x[3])%11-5):0n;
  let dot=0n,norm=0n;
  for(const x of pts)for(let i=0;i<4;i++){
   let X=i===1?Y2(x):0n,g=phi(plus(x,i,n))-phi(x),Y=i===0?Y1(x):i===1?Y2(x):0n;
   dot+=(X+g)*Y;norm+=sq(X+g);
  }
  ck(dot===sum2&&2n*norm>=sum2,"tree gauge tangent lower");gauge++;
 }
}
for(let n=3;n<=7;n++)for(let seed=1;seed<=31;seed++){
 let X=Array.from({length:n},(_,i)=>BigInt((seed*(i+1)+i*i)%13-6));
 let K=Array.from({length:n},(_,i)=>BigInt((seed+Math.min(i,n-i)**2)%9-4));
 let norm=X.reduce((s,v)=>s+sq(v),0n),k0=K.reduce((s,v)=>s+v,0n),q=0n,d=0n;
 for(let h=0;h<n;h++)for(let i=0;i<n;i++){q+=K[h]*X[i]*X[(i+h)%n];d+=K[h]*sq(X[(i+h)%n]-X[i]);}
 ck(2n*q===2n*k0*norm-d,"symmetric Hessian form");pairs++;
}
console.log("PASS denominator="+den+" APalias="+alias+" gauge="+gauge+" pairs="+pairs+" total="+(den+alias+gauge+pairs));
