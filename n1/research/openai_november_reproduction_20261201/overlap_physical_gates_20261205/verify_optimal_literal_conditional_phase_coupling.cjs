let n=0;const ok=x=>{if(!x)throw Error("exact "+n);++n;};
for(let a=1;a<=14;a++)for(let b=0;b<=13;b++)for(let c=1;c<=11;c++){
 const power=[a,2*b,3*c,0,-(a+b),-2*c,-(a+2),0];
 const wt=[b+1,c+2,a+1,3,b+2,c+1,a+2,b+3];
 const vals=power.flatMap((x,i)=>Array(wt[i]).fill(x)), M=vals.length;
 const pos=vals.filter(x=>x>0).sort((x,y)=>y-x),neg=vals.filter(x=>x<0).map(x=>-x).sort((x,y)=>y-x);
 const r=Math.min(pos.length,neg.length), H=vals.reduce((q,x)=>q+Math.abs(x),0),s=vals.reduce((q,x)=>q+x,0);
 const z=2*pos.slice(0,r).reduce((q,x,i)=>q+Math.min(x,neg[i]),0);
 const t=u=>[pos.filter(x=>x>u).length,neg.filter(x=>x>u).length];
 const max=Math.max(...pos,...neg);
 let opt=0,hb=0,sgn=0;
 for(let i=0;i<max;i++){
   const [p,q]=t(i);opt+=2*Math.min(p,q);hb+=2*p*q;sgn+=p-q;
 }
 ok(opt===z);ok(sgn===s);ok(Math.abs(s)<=H-opt);ok(hb<=M*opt);
 const direct=2*pos.reduce((u,x)=>u+neg.reduce((v,y)=>v+Math.min(x,y),0),0);
 ok(direct===hb);
 for(let step=1;step<7;step++){
   let L=0,U=0,fL=0,fU=0;
   for(let j=0;j<max;j+=step){
     const [up,uq]=t(j),[lp,lq]=t(j+step);
     L+=step*(lp-uq);U+=step*(up-lq);fL+=2*step*Math.min(lp,lq);fU+=2*step*Math.min(up,uq);
   }
   ok(L<=s&&s<=U);ok(U-L<=step*(pos.length+neg.length));
   ok(fL<=opt&&opt<=fU);ok(fU-fL<=step*M);
 }
}
console.log(n+" exact true-tail quantile optimum, independent acceptance, and signed-grid checks");
