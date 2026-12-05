const d=6n,K=[[3n,2n],[2n,4n]],step=v=>K.map(r=>r[0]*v[0]+r[1]*v[1]);
const f=[3n,-2n],wm=[12n,18n],wp=[18n,18n];
for(const [w,h] of [[wm,[0n,2n]],[wp,[3n,0n]]]) if(step(w).some((x,i)=>d*w[i]-x<d*h[i]))throw Error('supersolution');
let s=0n,q=d,ff=f,ww=wm,pp=wp,count=0;
for(let m=0;m<=60;m++){
 const exact=q*(f[0]+f[1]);
 if(!(s-ww[0]<=exact&&exact<=s+pp[0]))throw Error('interval');
 if(exact!==s+d*(ff[0]+ff[1]))throw Error('identity');
 count+=2; s=d*(s+ff[0]);q*=d;ff=step(ff);ww=step(ww);pp=step(pp);
}
console.log(count);