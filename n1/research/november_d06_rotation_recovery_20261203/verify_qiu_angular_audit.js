"use strict";
const assert=(p,m)=>{if(!p) throw Error(m)};
const gcd=(x,y)=>{x=x<0n?-x:x;y=y<0n?-y:y;while(y){let t=x%y;x=y;y=t;}return x}; 
const Q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d;}const g=gcd(n,d);if(!d)throw Error("zero");return [n/g,d/g]};
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]), neg=a=>[-a[0],a[1]], sub=(a,b)=>add(a,neg(b)), mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]), div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]), eq=(a,b)=>a[0]===b[0]&&a[1]===b[1], lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
const sq=a=>mul(a,a), pw=(a,n)=>{let s=Q(1);while(n--)s=mul(s,a);return s;};
let recur=0,minor=0,ident=0,residue=0,second=0;
for(let N=8;N<=28;N+=2)for(let m2=1;m2<=5;m2++){
 const H=N/2,n2=Q(N*N),A=Q(m2+2*N*N),ratio=div(A,n2);
 let a=[Q(1),div(A,mul(Q(2),n2))],b=[Q(0),div(Q(-N),mul(Q(2),n2))];
 for(let i=1;i<=H;i++){a.push(sub(mul(ratio,a[i]),a[i-1]));b.push(sub(mul(ratio,b[i]),b[i-1]));}
 let g0=div(sub(b[H-1],b[H+1]),sub(a[H+1],a[H-1]));
 let vals=a.map((t,j)=>add(mul(t,g0),b[j]));
 const g=j=>{j=(j%N+N)%N;return vals[Math.min(j,N-j)]};
 for(let j=0;j<N;j++){
  assert(eq(sub(mul(A,g(j)),mul(n2,add(g(j-1),g(j+1)))),Q(j===0?N:0)),"exact periodic Green");
  assert(lt(Q(0),g(j)),"positive Green");recur++;
 }
 for(let d=2;d<H;d++)for(let h=1;h<d&&d+h<H;h++){
  const diag=mul(sq(g(d)),sq(g(0))),off=mul(mul(g(d-h),g(d+h)),sq(g(0)));
  assert(lt(diag,off)&&lt(sub(sq(diag),sq(off)),Q(0)),"negative diagonal Gram");minor++;
 }
}
for(let N=8;N<=20;N+=2)for(let u=1;u<=4;u++){
 const r=Q(u,u+1);
 let g=j=>add(pw(r,j),pw(r,N-j));
 for(let d=2;d<N/2;d++)for(let h=1;h<d&&d+h<N/2;h++){
  const diff=sub(mul(g(d-h),g(d+h)),sq(g(d)));
  const rhs=mul(pw(r,N-2*h),sq(sub(Q(1),pw(r,2*h))));
  assert(eq(diff,rhs)&&lt(Q(0),rhs),"Green product identity");ident++;
 }
}
for(let u=0;u<=16;u++)for(let M=0;M<=8;M++){
 let x=BigInt(u),m=BigInt(M),z=-x-m;
 let ax=2n*(z*z+x*x),diag=z*z+6n*z*x+x*x;
 assert(ax===4n*x*x+4n*m*x+2n*m*m,"axial residue");
 assert(diag===-4n*x*x-4n*m*x+m*m,"diagonal residue");
 if(x>0n&&x>=m)assert(ax>0n&&diag<0n,"opposite signs");
 residue++;
}
for(let s=0;s<=20;s++)for(let a=1;a<=9;a++){
 let b=Q(1+s),h=Q(a,10),lhs=sub(add(div(Q(1),add(b,h)),div(Q(1),sub(b,h))),div(Q(2),b));
 let rhs=div(mul(Q(2),sq(h)),mul(b,sub(sq(b),sq(h))));
 assert(eq(lhs,rhs)&&!lt(rhs,div(mul(Q(2),sq(h)),pw(b,3))),"subtracted spectral bound");
 second++;
}
console.log(`PASS periodicGreen=${recur} diagonalMinors=${minor} GreenIdentity=${ident} residues=${residue} secondDifference=${second}`);
