const abs=x=>x<0n?-x:x,gcd=(a,b)=>b?gcd(b,a%b):abs(a);
class Q{constructor(n,d=1n){if(d<0n){n=-n;d=-d}const g=gcd(n,d);this.n=n/g;this.d=d/g}
 add(b){return new Q(this.n*b.d+b.n*this.d,this.d*b.d)}
 sub(b){return this.add(new Q(-b.n,b.d))}
 mul(b){return new Q(this.n*b.n,this.d*b.d)}
 div(b){return new Q(this.n*b.d,this.d*b.n)}
 le(b){return this.n*b.d<=b.n*this.d}
 eq(b){return this.n===b.n&&this.d===b.d}}
let n=0;const ok=x=>{if(!x)throw Error("fixture "+n);++n;};
const one=new Q(1n),two=new Q(2n),zero=new Q(0n);
for(let D=5n;D<=15n;D++)for(let s=1n;s<D;s++)for(let t=1n;t<D;t++)for(let j=1;j<=8;j++){
 let M=[new Q(1n,3n),new Q(2n,3n)],prod=one;
 for(let k=0;k<j;k++){
   let ub=one;const next=[zero,zero];
   for(let i=0;i<2;i++){
     const p=(s+BigInt(i+k))%(D-1n)+1n,q=(t+BigInt(2*i+k))%(D-1n)+1n;
     const w0=new Q(q*q,D*p),w1=new Q((D-q)**2n,D*(D-p)),W=w0.add(w1);
     if(ub.le(W))ub=W;
     const L0=new Q(q,p),L1=new Q(D-q,D-p);
     const l=L0.le(L1)?L0:L1,u=L0.le(L1)?L1:L0;
     ok(W.sub(one).le(u.sub(one).mul(one.sub(l))));
     next[0]=next[0].add(M[i].mul(w0)); next[1]=next[1].add(M[i].mul(w1));
   }
   prod=prod.mul(ub);M=next;ok(M[0].add(M[1]).le(prod));
 }
}
for(let a=1n;a<22n;a++)for(let b=1n;b<20n;b++)for(let c=1n;c<14n;c++){
 const pos=a+c,neg=b,den=pos+neg;
 const sig=new Q(pos-neg,den),dp=new Q(3n*a+17n*c,pos),dm=new Q(-5n);
 const ed=new Q(3n*a+17n*c-5n*b,den),esd=new Q(3n*a+17n*c+5n*b,den);
 ok(esd.sub(sig.mul(ed)).eq(one.sub(sig.mul(sig)).mul(dp.sub(dm)).div(two)));
}
console.log(n+" exact conditional likelihood, moving-path, and signed-sector covariance checks");
