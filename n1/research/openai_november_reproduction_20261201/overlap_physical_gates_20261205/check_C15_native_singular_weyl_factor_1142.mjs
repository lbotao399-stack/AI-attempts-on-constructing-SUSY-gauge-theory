// Exact fixture of the full exterior-polynomial identity. Node.js, no dependencies.
const p=1009,n=10;
const mod=x=>((x%p)+p)%p;
const bit=i=>1<<i, zero=()=>new Int32Array(1<<n);
const unit=()=>{let r=zero();r[0]=1;return r};
const term=(i,c)=>{let r=zero();r[i]=mod(c);return r};
const sum=(a,b)=>a.map((v,i)=>mod(v+b[i]));
function mul(a,b){
 const r=zero();
 for(let i=0;i<a.length;i++) if(a[i]) for(let j=0;j<b.length;j++) if(b[j]&&!(i&j)){
  let s=1; for(let t=0;t<n;t++) if(j&bit(t)){
   for(let k=t+1;k<n;k++) if(i&bit(k))s=-s;
  }
  r[i|j]=mod(r[i|j]+s*a[i]*b[j]);
 }return r;
}
function exp(a){
 let r=unit(),b=unit();
 for(let k=1;k<=n/2;k++){
  let inv=1;while(mod(inv*k)!==1)inv++;
  b=mul(b,a).map(v=>mod(inv*v));
  r=sum(r,b);
 }return r;
}
let asserts=0,nonnull=0;
for(let t=0;t<32;t++){
 let l=[];
 for(let i=0;i<4;i++){
  let a=zero();
  for(let j=0;j<8;j++) a[bit(j)]=mod((i===j?1:0)+(j>=4?(t+1)*(i+7)*(j+2)+i*i*j:j===((i+1)%4)?t:0));
  l.push(a);
 }
 if(t%4===0) l[3]=sum(l[0],l[2]);
 const W=l.reduce(mul,unit());
 if(W.some(Boolean))nonnull++;
 let missing=sum(mul(l[0],l[1]),mul(l[2],l[3]));
 let full=zero(); for(let j=0;j<8;j+=2)full=sum(full,term(bit(j)|bit(j+1),j+t+3));
 const mixed=sum(term(bit(0)|bit(8),23),sum(term(bit(6)|bit(9),17),term(bit(8)|bit(9),9)));
 full=sum(full,mixed);
 const reduced=sum(full,missing.map(x=>mod(-x)));
 const a=mul(W,exp(reduced)),b=mul(W,exp(full));
 for(let m=0;m<a.length;m++){if(a[m]!==b[m]) throw Error([t,m,a[m],b[m]]);asserts++;}
 if(t%4===0 && a.some(Boolean))throw Error('rank-deficient fixture');
 const stripped=mul(exp(full.map(x=>mod(-x))),a);
 for(let m=0;m<a.length;m++){if(stripped[m]!==W[m])throw Error('sign or stripping');asserts++;}
}
if(!nonnull)throw Error('vacuous fixture');
console.log({asserts,nonnull});
