// Exact algebra for positive validation upper bounds and oriented raw supports.
const ck=(x,msg)=>{if(!x)throw Error(msg); checks++};let checks=0;
const states=[];
for(let common of [750n,1250n])for(let z=0;z<16;z++){
 const raw=[common,...Array.from({length:4},(_,j)=>common+(z>>j&1?1n:-1n))];
 const y=[raw[0],...raw.slice(1).map(v=>v-raw[0])];
 states.push({raw,y});
}
const num=BigInt(states.length);
for(let j=0;j<5;j++){
 for(const key of ["raw","y"]){
  let ss=0n,s=0n,t=0n,min,max;
  for(const a of states){
   const x=a[key][j]; ss+=x*x;s+=x;
   min=min===undefined||x<min?x:min;max=max===undefined||x>max?x:max;
   for(const b of states)t+=(x-b[key][j])**2n;
  }
  const u=ss*num-s*s;
  ck(t===2n*u,"twin expectation");
  ck(4n*u<=num*num*(max-min)**2n,"range cap");
  ck(u===num*num*(j===0?62500n:key==="raw"?62501n:1n),"synthetic variance");
 }
}
for(let m=0n;m<=39n;m++)for(let c=0n;c<=23n;c++)for(let u=0n;u<=85n;u++){
 // m upper of observed average; c = L b/(2n). Same rational units can be used throughout.
 const x=(u<=m)||((u-m)**2n<=4n*c*u);
 const y=(u<=m+2n*c)||((u-m-2n*c)**2n<=4n*c*(m+c));
 ck(x===y,"variance inversion");
}
const z=[3n,5n,-7n,2n,11n],r=[7n,2n,3n,5n,1n];
const T=(v)=>[v[0],...v.slice(1).map((x,i)=>x+BigInt(i+1)*v[0])]; // H^{-1}
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n),abs=x=>x<0n?-x:x;
for(let i=0;i<5**5;i++){
 let j=i;
 const c=Array.from({length:5},()=>{const a=BigInt(j%5-2);j=Math.floor(j/5);return a;});
 const tc=[c[0]+c.slice(1).reduce((s,x,i)=>s+BigInt(i+1)*x,0n),...c.slice(1)];
 const wanted=dot(c,T(z))-dot(r,tc.map(abs));
 let best;
 for(let b=0;b<32;b++){
  const corner=z.map((x,k)=>x+(b>>k&1?r[k]:-r[k]));const q=dot(c,T(corner));
  best=best===undefined||q<best?q:best;
 }
 ck(best===wanted,"simultaneous support");
}
console.log(checks+" exact twin, lower-tail inversion and raw support comparisons");
