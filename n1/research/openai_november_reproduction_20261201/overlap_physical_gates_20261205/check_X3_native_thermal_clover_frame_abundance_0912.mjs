// Ordered physical clover leaves, axial-causal targets, and non-product history bound.
const one=[1,0,0,0],Z=[0,0,0,0],units=Array.from({length:8},(_,k)=>Array.from({length:4},(_,i)=>i===(k>>1)?((k&1)?-1:1):0));
const eq=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
const cj=([a,b,c,d])=>[a,-b,-c,-d];
const q=([a,b,c,d],[e,f,g,h])=>[a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e];
const qp=(...a)=>a.reduce(q,one),add=(a,b)=>a.map((v,i)=>v+b[i]);
const im=a=>a.slice(1);
let checks=0;const ck=b=>{if(!b)throw Error("thermal clover fixture");checks++;};
let seed=0x561a08ff;const draw=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return units[seed>>>29];};
const cl=(up,b,down,upm,bm,downm)=>[q(up,cj(b)),q(b,cj(down)),q(cj(downm),bm),q(cj(bm),upm)];
for(let n=0;n<1024;n++){
 const zm=draw(),zr=draw(),zl=draw(),v=draw(),w=draw(),vm=draw(),wm=draw(),p=draw(),pm=draw();
 const low=qp(cj(p),v),lowm=qp(cj(pm),vm),upper=q(w,v),upm=q(wm,vm);
 const leaves=cl(upper,v,low,upm,vm,lowm);
 for(const [i,expected] of [w,p,qp(cj(lowm),pm,lowm),qp(cj(vm),wm,vm)].entries())ck(eq(leaves[i],expected));
 const Lnew=cl(q(zm,v),v,low,upm,vm,lowm);
 ck(eq(Lnew[0],zm));for(let j=1;j<4;j++)ck(eq(Lnew[j],leaves[j]));
 const t=(u,a,b)=>qp(a,u,cj(b));
 const gauge=cl(t(upper,zr,zl),t(v,zr,zl),t(low,zr,zl),t(upm,zm,zr),t(vm,zm,zr),t(lowm,zm,zr));
 for(let j=0;j<4;j++)ck(eq(gauge[j],qp(zr,leaves[j],cj(zr))));
 // Exact chord inequality on each leaf; summing four then Cauchy.
 for(const el of leaves)ck(im(el).reduce((u,y)=>u+y*y,0)<=2*(1-el[0]));
 const ss=leaves.reduce(add,Z);ck(im(ss).reduce((u,y)=>u+y*y,0)<=8*leaves.reduce((u,y)=>u+1-y[0],0));
}
// Greedy independent sites on each transverse 3-torus; no upper-neighbor target can enter an offset.
for(let L=3;L<13;L++){
 const size=L**3,used=new Set(),blocked=new Set();
 const nb=(i,d,v)=>{const stride=L**d;const c=Math.floor(i/stride)%L;return i-c*stride+((c+v+L)%L)*stride;};
 for(let i=0;i<size;i++)if(!blocked.has(i)){used.add(i);blocked.add(i);for(let d=0;d<3;d++)for(const v of [-1,1])blocked.add(nb(i,d,v));}
 ck(used.size*7>=size);
 for(const i of used)for(let d=0;d<3;d++)for(const v of [-1,1])ck(!used.has(nb(i,d,v)));
}
// Source-independent conditional masses: a causal varying acceptance mask has one good
// of four coordinate choices per event. Test all subsets, arbitrary dependence on earlier history.
const pop=x=>x?1+pop(x&(x-1)):0;
for(let f=1;f<=32;f++)for(let mask=0;mask<64;mask++){
 let good=0;const run=(i,prev)=>{
 if(i===6){good++;return;}
 for(let x=0;x<4;x++){
  if((mask>>i&1)&&x!==((f+prev+i*i)%4))continue;
  run(i+1,(5*prev+7*x+i)%(f+7));
 }};
 run(0,0);ck(good===4**(6-pop(mask)));
}
for(let r=1;r<=128;r++)for(let l=1;l<=30;l++){
 const K=BigInt(r),L=BigInt(l),square=K*K;
 // Integrability exponents used in the shifted tube: r^3 * r^-2 and r^2 * r^-1.
 ck((8n*K**3n)*L*L===8n*(2n*K)**2n*K*L*L/4n);
 ck((4n*square)*L===2n*(2n*K)*K*L);
}
console.log(`${checks} exact ordered clover, axial target, causality and tube-power checks passed.`);
