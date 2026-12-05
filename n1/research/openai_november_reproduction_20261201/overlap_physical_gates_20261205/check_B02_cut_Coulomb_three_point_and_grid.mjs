// Exact rational 3G kernel bounds and off-grid sparse shell layout.
let n=0;
const ok=x=>{if(!x)throw Error("check "+n);n++;};
const c=x=>BigInt(x)**3n;
for(let a=0;a<=65;a++)for(let b=0;b<=65;b++)for(const d of [0,Math.abs(a-b),a+b,a+b+1]){
 // d can include the unit edge connecting the nearest endpoints.
 ok(c(1+d)<=4n*(c(1+a)+c(1+b)));
}
const D=(x,y,N)=>Math.min(Math.abs(x-y),N-Math.abs(x-y));
for(const [N,s] of [[32,4],[64,8],[96,8],[128,8]])for(const x of [0,1,s-1,s,s+1,N-1])
 for(let u=0;u<N;u+=Math.max(1,Math.floor(s/2))){
  let cnt=0;for(let y=0;y<N;y+=s)if(D(x,y,N)<=u)cnt++;
  ok(cnt<=Math.ceil(2*u/s)+2);
 }
for(let m=0;m<=16;m++)for(let a=0;a<=24;a++)for(let sign of [-1,1]){
 const z=m+sign*a;ok(z*z-m*m<=2*m*a+a*a);
}
console.log(n+" exact cubic three-point, sparse shell and local energy increment checks");