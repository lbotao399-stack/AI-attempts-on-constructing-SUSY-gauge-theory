import assert from 'node:assert/strict';
const rat=(a,b=1n)=>{
 a=BigInt(a);b=BigInt(b); if(b<0n){a=-a;b=-b;}
 let u=a<0n?-a:a,v=b;while(v){[u,v]=[v,u%v];}return [a/u,b/u];
};
const plus=([a,b],[c,d])=>rat(a*d+b*c,b*d),times=([a,b],[c,d])=>rat(a*c,b*d),div=([a,b],[c,d])=>rat(a*d,b*c);
const neg=([a,b])=>[-a,b],deq=(a,b)=>a[0]===b[0]&&a[1]===b[1],ge=([a,b],[c,d])=>a*d>=c*b;
const zero=rat(0n),one=rat(1n),sum=xs=>xs.reduce(plus,zero);
let n=0;const ok=x=>{assert(x);n++;};const eq=(a,b)=>ok(deq(a,b));
for(let z=1;z<=300;z++){
 const pairs=Array.from({length:5},(_,i)=>{
  const p=rat((z+3*i)%11+1),shared=(1n<<BigInt((z+i*12)%95))+1n;
  const lp=rat(shared*BigInt((z+5*i)%13+1),(z+7*i)%11+1);
  const c=rat((z+2*i)%7+1,(z+3*i)%8+1);
  return {p,lp,lm:times(lp,c),c,good:i<3};
 });
 const wp=pairs.map(x=>times(x.p,x.lp)),wm=pairs.map(x=>times(x.p,x.lm));
 const M=div(sum(wm),sum(wp));
 const pin=div(sum(wp.slice(3)),sum(wp));
 const c0=pairs.slice(0,3).map(x=>x.c).reduce((a,b)=>ge(a,b)?b:a);
 const c1=pairs.slice(3).map(x=>x.c).reduce((a,b)=>ge(a,b)?b:a);
 const lo=plus(times(c0,plus(one,neg(pin))),times(c1,pin));
 ok(ge(M,lo));
 eq(M,sum(pairs.map((x,j)=>times(x.c,div(wp[j],sum(wp))))));
 const Mtest=div(sum(wm.map(a=>times(a,rat(10n**50n)))),sum(wp.map(a=>times(a,rat(10n**50n)))));
 eq(Mtest,M);
 const sharp=pairs.map(x=>times(times(x.p,x.lp),x.good?c0:c1));
 eq(div(sum(sharp),sum(wp)),lo);
 const t=times(rat((z%7)+1,(z%5)+1),M),u=plus(times(rat((z%7)+1,(z%5)+1),sum(wm)),neg(sum(wp)));
 ok((t[0]>t[1])===(u[0]>0n));ok((t[0]===t[1])===(u[0]===0n));
}
eq(div(rat(109),rat(1099)),rat(109,1099));
ok(!ge(rat(109,1099),rat(9901,10000)));
// Exact exterior Rao–Blackwell with two separate histories and original order.
const bil=(x,y)=>x[0]*y[1]-2n*x[1]*y[0];
const norm=x=>x<0n?-x:x;
for(let z=1;z<=400;z++){
 const h=Array.from({length:8},(_,i)=>({b:i%3,w:BigInt((z+11*i)%23+1),
 v:[BigInt((z*9+i*24)%59-29),BigInt((z*5+i*19)%37-18)]}));
 const eta=[2n,1000000000000000000001n,53n+BigInt(z)];
 const g=Array.from({length:3},(_,b)=>h.filter(x=>x.b===b).reduce((a,x)=>[a[0]+x.w*x.v[0],a[1]+x.w*x.v[1]],[0n,0n]));
 let actual=0n,tilted=0n,ab=0n,tab=0n,proj=0n,tproj=0n,pab=0n,tpab=0n;
 for(const x of h)for(const y of h){
   const v=bil(x.v,y.v)*x.w*y.w,w=eta[x.b]*eta[y.b];
   actual+=v;tilted+=v*w;ab+=norm(v);tab+=norm(v)*w;
 }
 for(let a=0;a<3;a++)for(let b=0;b<3;b++){
   const v=bil(g[a],g[b]),w=eta[a]*eta[b];
   proj+=v;tproj+=v*w;pab+=norm(v);tpab+=norm(v)*w;
 }
 ok(actual===proj);ok(tilted===tproj);ok(ab>=pab);ok(tab>=tpab);
 for(const [v,c,d] of [[actual,ab,pab],[tilted,tab,tpab]]){
   if(v<0n&&d>-v)ok(ge(rat(d-v,d+v),rat(c-v,c+v)));
   if(v>=0n&&d>v)ok(ge(rat(d+v,d-v),rat(c+v,c-v)));
 }
}

// Exact cumulative summation by parts substitutes rational monotone likelihood
// ordinates for exp(-t*x), and adversarial within-bin ordering.
for(let z=1;z<=300;z++){
 const w=[243n,81n,27n,9n,3n,1n], q=w.map((_,j)=>BigInt((z*7+j*11)%41-20));
 const b=q.map((_,i)=>q.slice(0,i+1).reduce((a,x)=>a+x,0n));
 const direct=q.reduce((a,z,i)=>a+z*w[i],0n);
 const split=q.reduce((a,z,i)=>a+(i+1<q.length?(w[i]-w[i+1])*b[i]:w[i]*b[i]),0n);
 ok(direct===split);
 const U=q.slice(1).filter(v=>v<0n).map(v=>-v).reduce((a,x)=>a+x,0n);
 ok(direct>=w.at(-1)*b.at(-1)+(w[0]-w.at(-1))*(b[0]-U));
}
console.log(n,'exact native sign-strata odds / weighted exception / exterior projection checks');
