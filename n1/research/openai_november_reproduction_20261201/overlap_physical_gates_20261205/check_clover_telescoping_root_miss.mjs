// Exact symbolic temporal-clover telescope and monotone-root thin slab replay.
console.log((()=>{
const add=(x,i,d,N)=>x.map((a,j)=>j===i?(a+d+N)%N:a);
const M=(x)=>x.join(",");
let telescope=0, paths=0, ratios=0;
for(let N=6;N<=96;N+=6) for(let i=0;i<3;i++){
 const t=N/3;
 for(const z of [t-1,t,t+1]){
  const out=new Map();
  const plus=[3,1], minus=[3,-1], xp=[i,1], xm=[i,-1];
  const loops=[[plus,xp,minus,xm],[xp,minus,xm,plus],[minus,xm,plus,xp],[xm,plus,xp,minus]];
  for(let q=0;q<N;q++) for(const loop of loops){
   let y=[0,0,0,z],h=0; y[i]=q;
   for(const [mu,d] of loop){
    if(mu===3){
     const start=d===1?y:add(y,3,-1,N), pow=d===1?h:h-1;
     const k=M(start)+":"+pow;
     out.set(k,(out.get(k)||0)+d);h+=d;
    }
    y=add(y,mu,d,N);
   }
   if(h!==0)throw Error("noncontractible clover");
  }
  if([...out.values()].some(v=>v))throw Error("nonzero sum "+N+"/"+i+"/"+z);
  telescope++;
 }
}
for(const b of [9,27,81,243]) {
 const L=b/3,w=Math.max(1,Math.floor(Math.cbrt(b)/2));
 const edits=new Set();
 for(let m=1;m<=3;m++)for(let z=m*L-w;z<m*L;z++)edits.add(z);
 const powers=[], choices=[0,1,L-1,L,2*L,b-1];
 for(let p=b/3;p>=1;p/=3)powers.push(p);
 for(let x=0;x<b;x++)for(const y of choices)for(const z of choices)for(const t of choices){
  if(x%L>=L-w)continue;
  const leaf=[x,y,z,t];let at=[0,0,0,0],n=0;
  for(const p of powers) for(let mu=0;mu<4;mu++){
   const to=p*Math.floor(leaf[mu]/p);
   for(let a=at[mu];a<to;a++)if(mu===0&&at[1]===0&&at[2]===0&&at[3]===0&&edits.has(a))n++;
   at[mu]=to;
  }
  if(n!==Math.floor(x/L)*w)throw Error("root carrier changed outside thin slab");
  paths++;
 }
}
for(let s=2n;s<=50n;s++){
 // N=s^3, w=s: (w/N)^2/(1/N)=1/s, so detector contact is little-o(low gap).
 const N=s**3n,w=s;
 if(w*w>=N)throw Error("wrong scale");
 ratios++;
}
return {telescope,paths,ratios};})());
