const abs=a=>a<0n?-a:a,g=(a,b)=>b?g(b,a%b):abs(a);
class Q{constructor(n,d=1n){if(d<0n){n=-n;d=-d;}let t=g(n,d);this.n=n/t;this.d=d/t;}
add(x){return new Q(this.n*x.d+x.n*this.d,this.d*x.d);}
neg(){return new Q(-this.n,this.d);}sub(x){return this.add(x.neg());}
mul(x){return new Q(this.n*x.n,this.d*x.d);}div(x){return new Q(this.n*x.d,this.d*x.n);}
eq(x){return this.n*x.d===x.n*this.d;}}
const o=new Q(1n),z=new Q(0n),two=new Q(2n);let n=0;
for(let a=-69n;a<=69n;a++){
 const x=new Q(a,69n),ts=[o,x];
 for(let m=2;m<=32;m++){ts.push(two.mul(x).mul(ts[m-1]).sub(ts[m-2]));
  let p=new Q(1n,BigInt(m));for(let j=1;j<m;j++)p=p.add(new Q(BigInt(2*(m-j)),BigInt(m*m)).mul(ts[j]));
  if(!o.sub(x).mul(p).eq(o.sub(ts[m]).div(new Q(BigInt(m*m)))))throw Error('Fejer endpoint identity');n++;
 }}
const I=[[1n,0n],[0n,1n]],add=(A,B,k=1n)=>A.map((r,i)=>r.map((x,j)=>x+k*B[i][j]));
const M=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,x,k)=>s+x*B[k][j],0n)));
const eq=(A,B)=>A.every((r,i)=>r.every((x,j)=>x===B[i][j]));
for(let a=0;a<31;a++){
 const X=[[BigInt(a%5),1n],[1n,BigInt(a%3-1)]],Y=[[1n,BigInt(a%7-2)],[BigInt(a%7-2),-2n]];
 const A=[I,X],B=[I,Y],U=[I,add(X,X)],E=add(X,Y,-1n);
 for(let m=2;m<=14;m++){
  A.push(add(M(X,A[m-1]),add(M(X,A[m-1]),A[m-2],-1n)));
  B.push(add(M(Y,B[m-1]),add(M(Y,B[m-1]),B[m-2],-1n)));
  U.push(add(M(X,U[m-1]),add(M(X,U[m-1]),U[m-2],-1n)));
  let D=M(U[m-1],E);
  for(let k=1;k<m;k++)D=add(D,M(M(U[m-1-k],E),B[k]),2n);
  if(!eq(D,add(A[m],B[m],-1n)))throw Error('noncommuting Chebyshev divided difference');n++;
 }}
console.log(n);
