const abs=a=>a<0n?-a:a,g=(a,b)=>b?g(b,a%b):abs(a);
class Q{constructor(n,d=1n){if(d<0n){n=-n;d=-d;}let t=g(n,d);this.n=n/t;this.d=d/t;}
add(x){return new Q(this.n*x.d+x.n*this.d,this.d*x.d);}
neg(){return new Q(-this.n,this.d);}sub(x){return this.add(x.neg());}
mul(x){return new Q(this.n*x.n,this.d*x.d);}div(x){return new Q(this.n*x.d,this.d*x.n);}
pow(k){return new Q(this.n**BigInt(k),this.d**BigInt(k));}
eq(x){return this.n*x.d===x.n*this.d;}
abs(){return new Q(abs(this.n),this.d);}
le(x){return this.n*x.d<=x.n*this.d;}}
const z=new Q(0n),o=new Q(1n),two=new Q(2n);
let n=0;
for(let N=4;N<=24;N+=2)for(let j=1n;j<=15n;j++)for(const c of [o,two]){
 const l=new Q(j,17n), inv=o.div(l),d=c.mul(inv.sub(l)),a=c.mul(inv.add(l));
 const G=k=>l.pow(Math.abs(k)).sub(l.pow(N-Math.abs(k))).div(d.mul(o.add(l.pow(N))));
 for(let k=0;k<N;k++){
  if(!a.mul(G(k)).sub(c.mul(G(k-1).add(G(k+1)))).eq(k===0?o:z))throw Error('AP Green recurrence');n++;
  if(k>0&&!G(k+1).sub(G(k-1)).abs().le(two.mul(l).div(c)))throw Error('uniform sine');if(k>0)n++;
 }}
const rot=i=>{let k=i%3,m=i%2?-1n:1n;return Array.from({length:3},(_,x)=>Array.from({length:3},(_,y)=>(x+k)%3===y?(x<2?m:1n):0n));};
const T=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const M=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((v,x,k)=>v+x*B[k][j],0n)));
const add=(A,B,c=1n)=>A.map((r,i)=>r.map((x,j)=>x+c*B[i][j]));
const eq=(A,B)=>A.every((r,i)=>r.every((x,j)=>x===B[i][j]));
for(let s=0;s<80;s++){
const d=2+s%12,U=Array.from({length:d+1},(_,j)=>rot(s+2*j)),x=Array.from({length:d},(_,j)=>rot(s+j)),y=Array.from({length:d},(_,j)=>rot(2*s+j*j));
let X=rot(0),Y=rot(0),D=add(rot(0),rot(0),-1n);
for(let j=0;j<d;j++){const w=add(M(M(x[j],U[j+1]),T(y[j])),U[j],-1n);
D=add(D,M(M(X,w),T(Y)));X=M(X,x[j]);Y=M(Y,y[j]);}
if(!eq(D,add(M(M(X,U[d]),T(Y)),U[0],-1n)))throw Error('actual tube telescoping');n++;
}
console.log(n);
