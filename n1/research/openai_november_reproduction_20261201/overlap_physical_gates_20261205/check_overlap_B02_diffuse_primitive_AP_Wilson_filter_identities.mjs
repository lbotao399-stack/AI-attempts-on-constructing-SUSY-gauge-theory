const abs=x=>x<0n?-x:x,g=(a,b)=>b?g(b,a%b):abs(a);
class Q{constructor(n,d=1n){if(d<0n){n=-n;d=-d;}let t=g(n,d);this.n=n/t;this.d=d/t;}
add(v){return new Q(this.n*v.d+v.n*this.d,this.d*v.d);} neg(){return new Q(-this.n,this.d);}sub(v){return this.add(v.neg());}
mul(v){return new Q(this.n*v.n,this.d*v.d);}div(v){return new Q(this.n*v.d,this.d*v.n);}pow(k){return k<0?new Q(this.d**BigInt(-k),this.n**BigInt(-k)):new Q(this.n**BigInt(k),this.d**BigInt(k));}eq(v){return this.n*v.d===v.n*this.d;}}
let n=0;const one=new Q(1n),two=new Q(2n),zero=new Q(0n);
for(let a=1n;a<=30n;a++)for(let b=1n;b<=12n;b++){
const r=new Q(a+10n,10n),w=new Q(b-8n,9n),K=r.pow(2).add(w.mul(two)).add(one);
if(!K.eq(r.add(w).mul(two).add(r.sub(one).pow(2))))throw Error('Wilson denominator');
const eps=new Q(b,13n),d=new Q(a,31n),x=d.pow(2).add(eps.pow(2)),T=one.sub(x.div(two));let G=zero;
for(let k=0;k<8;k++){G=G.add(T.pow(k).div(two));
 if(!G.add(T.pow(k+1).div(x)).eq(x.pow(-1)))throw Error('Neumann exact');
}
n+=9;
}
console.log(n);
