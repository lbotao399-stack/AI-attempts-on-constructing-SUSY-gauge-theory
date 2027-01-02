// Exact integer incidence diagnostic for actualCandidateShortestLift,
// actualBasedLinkLoop, bubbleLoops, and actualWindingOccurrences.
// No floating-point arithmetic or field evaluation. Tests finite
// coordinate folds separately from unwrapped physical loops.
// Expected: 44880 periodic, 6016 winding occurrences, max 204 swaps,
// max 66 emitted links, 9604 unwrapped, exact_signed_cochain true.
const mod=(x,n)=>((x%n)+n)%n;
const route=(z)=>z.flatMap((v,a)=>Array(Math.abs(v)).fill((v<0?-1:1)*(a+1)));
const rev=w=>w.slice().reverse().map(a=>-a);
const add=(x,s)=>{const y=x.slice();y[Math.abs(s)-1]+=s>0?1:-1;return y};
function croute(u,v,n){return route(v.map((y,a)=>{const z=mod(y-u[a],n);return 2*z<n?z:z-n;}))}
function walk(w,n){let x=[0,0,0,0],c=new Map;for(const s of w){const a=Math.abs(s)-1;if(s<0)x=add(x,s);let p=n?x.map(y=>mod(y,n)):x;const k=p.join(",")+":"+a;c.set(k,(c.get(k)||0)+(s>0?1:-1));if(s>0)x=add(x,s);}return c}
function sumMaps(ms){let c=new Map;for(const m of ms)for(const[k,v]of m)c.set(k,(c.get(k)||0)+v);return c;}
function equal(a,b){for(const[k,v]of a)if(v!==(b.get(k)||0))return false;for(const[k,v]of b)if(v!==(a.get(k)||0))return false;return true;}
function bubble(w,n){let p=w.slice(),out=[];for(let k=0;k<w.length*w.length;k++){let j=-1;for(let i=0;i<p.length-1;i++)if(Math.abs(p[i+1])<Math.abs(p[i])){j=i;break;}if(j<0)break;let pre=p.slice(0,j),a=p[j],b=p[j+1];out.push(pre.concat([a,b,-a,-b],rev(pre)));p[j]=b;p[j+1]=a;}let winds=[];if(n)for(let a=0;a<4;a++){let net=p.reduce((t,s)=>t+(Math.abs(s)===a+1?Math.sign(s):0),0);if(net%n!==0)throw Error("periodicity");for(let k=0;k<Math.abs(net)/n;k++)winds.push(Array(n).fill(Math.sign(net)*(a+1)));}return {out,winds,p};}
let u=[0,0,0,0],tests=0,wind=0,maxsw=0,maxloop=0;
for(const N of [3,4,5,6,7,9])for(let ix=0;ix<N**4;ix++){let x=[ix%N,Math.floor(ix/N)%N,Math.floor(ix/N**2)%N,Math.floor(ix/N**3)%N];for(let a=1;a<=4;a++){let y=add(x,a).map(v=>mod(v,N));let w=croute(u,x,N).concat([a],rev(croute(u,y,N)));let b=bubble(w,N);if(!equal(walk(w,N),sumMaps([...b.out,...b.winds].map(q=>walk(q,N)))))throw Error("cochain "+N+" "+ix+" "+a);if(b.out.length>w.length*(w.length-1)/2||b.out.some(q=>q.length>2*w.length+4))throw Error("length");tests++;wind+=b.winds.length;maxsw=Math.max(maxsw,b.out.length);maxloop=Math.max(maxloop,...b.out.map(q=>q.length));}}
let t2=0;
for(let a=-3;a<=3;a++)for(let b=-3;b<=3;b++)for(let c=-3;c<=3;c++)for(let d=-3;d<=3;d++){let x=[a,b,c,d];for(let mu=1;mu<=4;mu++){let y=add(x,mu);let w=route(x).concat([mu],rev(route(y)));let b=bubble(w,0);if(!equal(walk(w,0),sumMaps(b.out.map(q=>walk(q,0)))))throw Error("unwrapped");if(w.length>2*x.reduce((s,v)=>s+Math.abs(v),0)+2||b.out.length>w.length*(w.length-1)/2||b.out.some(q=>q.length>2*w.length+4))throw Error("length");t2++;}}
console.log(JSON.stringify({periodic_cases:tests,windings:wind,maxsw,maxloop,unwrapped_cases:t2,exact_signed_cochain:true}));
