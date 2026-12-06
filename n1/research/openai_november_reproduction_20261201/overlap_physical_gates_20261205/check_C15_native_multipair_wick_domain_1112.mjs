// Finite-field check of exact Wick stripping and contraction by tag degree.
// d=3 is a square root of 1/3 modulo 13. No physical vacuum integral is evaluated.
const P=13,d=3,m=x=>(x%P+P)%P;
function pow(x,n){let a=1;while(n-- >0)a=m(a*x);return a;}
const inv=x=>pow(x,11),pc=x=>{let n=0;while(x){x&=x-1;n++;}return n;};
const plus=(a,b)=>a.map((x,i)=>m(x+b[i]));
function mul(a,b){const o=Array(a.length).fill(0);for(let i=0;i<a.length;i++)if(a[i])for(let j=0;j<b.length;j++)if(b[j]&&!(i&j)){
 let q=0;for(let x=i;x;x&=x-1)q+=pc(j&((x&-x)-1));o[i|j]=m(o[i|j]+(q%2?-1:1)*a[i]*b[j]);}return o;}
let count=0;function chk(x){if(!x)throw Error("check "+count);count++;}
for(let p=1;p<=4;p++){
 const M=1<<(2*p+2),base=Array(M).fill(0);base[0]=1;
 const scale=a=>a.map((v,i)=>m(v*pow(d,pc(i&((1<<(2*p))-1)))));
 const gauss=c=>{let out=base.slice();for(let j=0;j<p;j++){let x=base.slice();x[3<<(2*j)]=c;out=mul(out,x);}return out;};
 for(let b=1;b<13;b++) {
  const s=m((1+inv(b))*inv(2)),c=inv(3),t=m(d*d*s+c);
  chk(mul(gauss(s),gauss(-s)).every((v,i)=>v===base[i]));
  for(let seed=1;seed<=3;seed++){
   const W=base.map((v,i)=>i===0?1:(pc(i>>(2*p))===0?0:m(seed*pc(i)*((i*i+2)%17))));
   const out=mul(gauss(c),scale(mul(gauss(s),W)));
   const got=mul(gauss(-t),out), want=scale(W);
   for(let i=0;i<M;i++)chk(got[i]===want[i]);
  }
 }
}
console.log(count+" exact Wick-strip and degree propagation checks");