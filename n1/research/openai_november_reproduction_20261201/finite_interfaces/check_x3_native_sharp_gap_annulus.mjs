let checks=0,positive=0,strict=0;
function f(a,b=1){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}return [a,b]}
const add=([a,b],[c,d])=>f(a*d+b*c,b*d),neg=([a,b])=>f(-a,b),sub=(a,b)=>add(a,neg(b)),mul=([a,b],[c,d])=>f(a*c,b*d),div=([a,b],[c,d])=>f(a*d,b*c),cmp=([a,b],[c,d])=>a*d-b*c,sq=a=>mul(a,a),z=f(0),one=f(1),two=f(2);
function assert(x){if(!x)throw Error('certificate');checks++}
function w2(mu,L,H){if(cmp(L,H)===0n)return [[L,one]];const w=div(sub(mu,L),sub(H,L));return [[L,sub(one,w)],[H,w]]}
const sum=q=>q.reduce(add,z);
for(let j=0;j<11;j++)for(let j2=1;j2<=13;j2++)for(let u=0;u<=51;u++)for(let k=0;k<=31;k++){
 const a=f(j,5),b=add(a,f(j2,6)),mu=f(u,15),v=u===0?z:f(k*k,1200), c=div(add(a,b),two),r=div(sub(b,a),two),d0=sub(mu,c),d=cmp(d0,z)<0n?neg(d0):d0;
 const inBand=x=>cmp(x,a)>0n&&cmp(x,b)<0n;
 let w,ans,poly=()=>z;
 if(!inBand(mu)||cmp(v,sub(sq(r),sq(d)))>=0n){
   ans=z;
   if(cmp(mu,z)===0n)w=[[z,one]];
   else if(cmp(mu,a)<=0n)w=cmp(v,mul(mu,sub(b,mu)))<=0n?w2(mu,sub(mu,div(v,sub(b,mu))),b):w2(mu,z,add(mu,div(v,mu)));
   else if(cmp(mu,b)>=0n)w=cmp(mu,b)===0n?w2(mu,z,add(mu,div(v,mu))):w2(mu,b,add(mu,div(v,sub(mu,b))));
   else w=w2(mu,a,add(mu,div(v,sub(mu,a))));
 }else{
   ++positive;
   const e=sub(r,d),v0=mul(d,e),basic=sub(one,div(add(sq(d),v),sq(r)));
   if(cmp(v,v0)<=0n){
      const left=cmp(mu,c)<=0n, h=(left?add:sub)(mu,div(v,e)), t=left?a:b, kappa=sub(h,t);
      ans=div(sq(e),add(sq(e),v));poly=x=>sub(one,div(sq(sub(x,h)),sq(kappa)));
      w=left?w2(mu,t,h):w2(mu,h,t);
      if(cmp(ans,basic)>0n)strict++;
   }else{
      ans=basic;poly=x=>div(mul(sub(x,a),sub(b,x)),sq(r));
      const wp=div(sub(add(one,div(sub(mu,c),r)),ans),two);
      const wm=sub(sub(one,ans),wp);
      w=[[a,wm],[c,ans],[b,wp]];
   }
 }
 assert(w.every(([x,p])=>cmp(x,z)>=0n&&cmp(p,z)>=0n));
 assert(cmp(sum(w.map(([x,p])=>p)),one)===0n);
 assert(cmp(sum(w.map(([x,p])=>mul(x,p))),mu)===0n);
 assert(cmp(sum(w.map(([x,p])=>mul(sq(sub(x,mu)),p))),v)===0n);
 assert(cmp(sum(w.filter(([x])=>inBand(x)).map(([x,p])=>p)),ans)===0n);
 assert(cmp(sum(w.map(([x,p])=>mul(poly(x),p))),ans)===0n);
 assert([z,a,b,mu,add(b,one),c].every(x=>cmp(poly(x),inBand(x)?one:z)<=0n));
}
console.log({checks,positive,strict});
