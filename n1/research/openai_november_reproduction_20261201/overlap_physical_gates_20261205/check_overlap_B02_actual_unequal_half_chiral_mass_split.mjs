const abs=a=>a<0n?-a:a,gcd=(a,b)=>b?gcd(b,a%b):abs(a);
class Q{constructor(n,d=1n){if(d<0n){n=-n;d=-d;}let g=gcd(n,d);this.n=n/g;this.d=d/g;}
add(x){return new Q(this.n*x.d+x.n*this.d,this.d*x.d);}
neg(){return new Q(-this.n,this.d);}
sub(x){return this.add(x.neg());}
mul(x){return new Q(this.n*x.n,this.d*x.d);}
div(x){return new Q(this.n*x.d,this.d*x.n);}
pow(k){return k>=0?new Q(this.n**BigInt(k),this.d**BigInt(k)):new Q(this.d**BigInt(-k),this.n**BigInt(-k));}
eq(x){return this.n*x.d===x.n*this.d;}}
const z=new Q(0n),o=new Q(1n),two=new Q(2n);let n=0;
for(let j=0n;j<=36n;j++)for(let k=1n;k<=29n;k++){
 const c=new Q(1n-j*j,1n+j*j),s=new Q(2n*j,1n+j*j),m=new Q(k,29n);
 const a=o.add(m).div(two),b=o.sub(m).div(two),x=a.add(b.mul(c)),y=b.mul(s),d=x.pow(2).add(y.pow(2));
 const K=d.pow(-1), L=x.div(d);
 if(!L.eq(o.add(m.div(o.add(m)).mul(K.sub(o)))))throw Error('exact same-chiral contact');
 if(K.n<K.d)throw Error('positive K-I');
 n+=2;
}
for(let k=1n;k<27n;k++)for(let r=0;r<=6;r++){
 const m=new Q(k,27n),P=m.pow(r),g=r===1?o:z, zeroTrace=r===0?z:new Q(BigInt(2*r)).mul(m.pow(-2).sub(o)).mul(P).mul(m);
 const rem=r===0?z:new Q(BigInt(2*r)).mul(m.pow(r-1).sub(m.pow(r+1)));
 if(!zeroTrace.eq(rem)||(!g.eq(z)&&r!==1))throw Error('zero-mode mass power');n++;
}
console.log(n);
