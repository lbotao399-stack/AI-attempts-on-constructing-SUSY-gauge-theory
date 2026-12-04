// Exact rational balanced-partner AP band and differentiated-read replay.
const g=(a,b)=>b?g(b,a%b):a<0n?-a:a;
const q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}const d=g(a,b);return[a/d,b/d]};
const one=q(1),two=q(2),four=q(4);
const add=([a,b],[c,d])=>q(a*d+b*c,b*d),sub=([a,b],[c,d])=>q(a*d-b*c,b*d),mul=([a,b],[c,d])=>q(a*c,b*d),div=([a,b],[c,d])=>q(a*d,b*c);
const pow=([a,b],n)=>q(a**BigInt(n),b**BigInt(n)),cmp=([a,b],[c,d])=>a*d-b*c;
const w=r=>pow(div(sub(one,r),add(one,r)),2), K=(r,n,k)=>div(add(pow(r,k),pow(r,n-k)),add(one,pow(r,n)));
let count=0;
const ck=x=>{if(!x)throw Error('exact AP partner replay');count++};
for(let n=8;n<=42;n++){
 const rL=q(47,48),rU=q(11,12);
 for(let j=1;j<n/2;j+=2)for(let l=j+1;l<=n/2;l+=2){
  const f=r=>div(K(r,n,l),K(r,n,j));
  const k=f(rU),wL=w(rL), c=mul(sub(w(rU),wL),sub(f(rL),k));
  ck(c[0]>0n);
  let prev=q(0);
  for(let t=7;t<=64;t++){
   const r=q(t,64),kj=K(r,n,j),kl=K(r,n,l),f0=f(r);
   ck(cmp(f0,prev)>=0n);prev=f0;
   ck(cmp(f0,mul(two,pow(r,l-j)))<=0n);
   const left=mul(sub(w(r),wL),sub(kl,mul(k,kj)));
   const within=cmp(r,rU)>0n&&cmp(r,rL)<0n;
   ck(within?left[0]>0n:left[0]<=0n);
   ck(cmp(left,mul(c,kj))<=0n);
   const diff=sub(sub(add(K(r,n,l-1),K(r,n,l+1)),mul(two,kl)),mul(four,mul(w(r),kl)));
   const exact=mul(kl,div(pow(sub(one,r),4),mul(r,pow(add(one,r),2))));
   ck(cmp(diff,exact)===0n&&exact[0]>=0n);
  }
 }
}
const n=36,j=1,l=12,rL=q(71,72),rU=q(11,12),k=div(K(rU,n,l),K(rU,n,j)),wL=w(rL);
const C=(r)=>mul(sub(w(r),wL),sub(K(r,n,l),mul(k,K(r,n,j))));
const mixed=add(C(q(35,36)),add(mul(q(1,20),C(q(1))),mul(q(1,10000),C(q(1,2)))));
ck(C(q(1))[0]<0n&&C(q(1,2))[0]<0n);
ck(mixed[0]>0n);
console.log(count+' exact balanced native AP band, derivative and mixed spectral fixture checks');
