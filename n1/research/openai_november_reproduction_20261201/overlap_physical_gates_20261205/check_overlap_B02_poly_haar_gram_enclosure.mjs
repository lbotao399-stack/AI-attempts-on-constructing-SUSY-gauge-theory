const abs=x=>x<0n?-x:x;
const gcd=(a,b)=>b?gcd(b,a%b):abs(a);
class Q{constructor(a,b=1n){if(b<0n){a=-a;b=-b;}const g=gcd(a,b);this.a=a/g;this.b=b/g;}
add(o){return new Q(this.a*o.b+o.a*this.b,this.b*o.b);}
sub(o){return this.add(o.mul(new Q(-1n)));}
mul(o){return new Q(this.a*o.a,this.b*o.b);}
le(o){return this.a*o.b<=o.a*this.b;}
eq(o){return this.le(o)&&o.le(this);}
pow(n){return new Q(this.a**BigInt(n),this.b**BigInt(n));}}
const Z=new Q(0n), U=new Q(1n);
let checks=0;
for(let d=1;d<=18;d++)for(let a=1;a<=d;a++){
 const lam=new Q(BigInt(a),BigInt(d)), t=U.sub(lam.pow(2));
 let c=U, S=Z;
 for(let m=0;m<=60;m++){
  S=S.add(c.mul(t.pow(m))); const err=U.sub(lam.mul(S));
  if(!Z.le(err)||!err.le(t.pow(m+1)))throw Error('sign tail');
  c=c.mul(new Q(BigInt(2*m+1),BigInt(2*m+2)));checks++;
 }
}
let moments=[U], right=U;
for(let k=1;k<=48;k++){
 moments[k]=moments[k-1].mul(new Q(BigInt(2*k-1),BigInt(2*k+2)));
 right=right.mul(new Q(BigInt(2*k+1),BigInt(2*k+2)));
 let binom=1n,left=Z;
 for(let j=0;j<=k;j++){
   left=left.add(moments[j].mul(new Q(j%2?-binom:binom)));
   binom=binom*BigInt(k-j)/BigInt(j+1);
 }
 if(!left.eq(right))throw Error('quaternion beta'); checks++;
}
console.log(checks);