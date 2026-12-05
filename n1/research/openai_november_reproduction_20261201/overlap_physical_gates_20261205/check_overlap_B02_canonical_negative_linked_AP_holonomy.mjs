const abs=a=>a<0n?-a:a, gcd=(a,b)=>b?gcd(b,a%b):abs(a);
class Q{constructor(n,d=1n){if(d<0n){n=-n;d=-d;}let g=gcd(n,d);this.n=n/g;this.d=d/g;}
add(x){return new Q(this.n*x.d+x.n*this.d,this.d*x.d);}
neg(){return new Q(-this.n,this.d);}
sub(x){return this.add(x.neg());}
mul(x){return new Q(this.n*x.n,this.d*x.d);}
div(x){return new Q(this.n*x.d,this.d*x.n);}
pow(k){return k<0?new Q(this.d**BigInt(-k),this.n**BigInt(-k)):new Q(this.n**BigInt(k),this.d**BigInt(k));}
eq(x){return this.n*x.d===x.n*this.d;}
}
const one=new Q(1n),zero=new Q(0n),mom=k=>k===0?one:Math.abs(k)===1?new Q(-1n,2n):zero;
const I=k=>one.sub(mom(k).mul(new Q(2n))).sub(mom(k-1).mul(new Q(2n)));
let ck=0;
for(let k=-32;k<=32;k++){let expected=k===0||k===1?0n:k===-1||k===2?2n:1n;if(!I(k).eq(new Q(expected)))throw Error('Haar');ck++;}
for(const b0 of [2n,4n,6n])for(let h=1n;h<=7n;h++)for(let m=2;m<=15;m++){
 let b=new Q(b0),l=new Q(h,7n*b0),z=l.pow(2*m),r=b.mul(l.add(one.div(l))).sub(b.pow(2)).pow(-1);
 let a=z.mul(new Q(2n).add(z)).div(one.add(z)).neg(),bp=z.mul(a).neg();
 let f=a.div(l).add(l.mul(bp)),diag=a.add(bp);
 let direct=f.sub(b.mul(r).mul(diag)),fact=a.mul(one.div(l).sub(b.mul(r)).add(z.mul(b.mul(r).sub(l))));
 if(!direct.eq(fact)||fact.n>=0n)throw Error('AP sign');ck++;
 // Multiply the proposed forward and reverse winding series by (1+z)
 // and compare first 17 exact formal coefficients, no numerical summation.
 for(let k=0;k<=16;k++){
 let cf=k===0?zero:I(-k).mul(new Q(k%2?-1n:1n));
 let cr=k===0?zero:I(k).mul(new Q(k%2?-1n:1n));
 let pf=k<2?zero:I(1-k).mul(new Q(k%2?1n:-1n));
 let pr=k<2?zero:I(k-1).mul(new Q(k%2?1n:-1n));
 if(!cf.add(pf).eq(new Q(k===1?-2n:k===2?-1n:0n))||!cr.add(pr).eq(new Q(k===2?2n:k===3?1n:0n)))throw Error('wrapping');ck+=2;
 }
}
console.log(ck);
