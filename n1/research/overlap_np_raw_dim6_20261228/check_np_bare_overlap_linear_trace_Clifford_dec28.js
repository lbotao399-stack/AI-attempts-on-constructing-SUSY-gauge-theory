// Floating Clifford-algebra check of exact first overlap response trace.
const mulc=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],addc=([a,b],[c,d])=>[a+c,b+d];
const z=()=>Array.from({length:16},()=>[0,0]),basis=(i,a=1,b=0)=>{let r=z();r[i]=[a,b];return r};
const add=(a,b)=>a.map((x,i)=>addc(x,b[i])),scale=(a,x)=>a.map(e=>[e[0]*x,e[1]*x]);
const sign=(i,j)=>{let n=0;for(let q=0;q<4;q++)if(i>>q&1)for(let r=0;r<q;r++)n+=j>>r&1;return n%2?-1:1};
const mul=(a,b)=>{let c=z();for(let i=0;i<16;i++)for(let j=0;j<16;j++){let [r,s]=mulc(a[i],b[j]),t=sign(i,j);c[i^j]=addc(c[i^j],[t*r,t*s])}return c};
const prod=(...a)=>a.reduce(mul);
function free(p){const s=p.map(Math.sin),b=3-p.map(Math.cos).reduce((x,y)=>x+y),w=Math.sqrt(b*b+s.reduce((x,y)=>x+y*y,0)),r=s.map(x=>x/(w+b));return {w,r,V:s.reduce((q,x,i)=>add(q,basis(1<<i,0,x/w)),basis(0,b/w)),Dinv:r.reduce((q,x,i)=>add(q,basis(1<<i,0,-x)),basis(0))}}
let peak=0,tests=0;
for(let a=1;a<=32;a++){let p=[0,1,2,3].map((_,j)=>Math.sin(a*(j+1))*2.7),k=[0,1,2,3].map((_,j)=>Math.cos(a*(j+3))*1.2),f=free(p),h=free(p.map((x,i)=>x+k[i])),g=basis(15);
for(let nu=0;nu<4;nu++){let theta=p[nu]+k[nu]/2,W1=add(basis(0,0,-Math.sin(theta)),basis(1<<nu,Math.cos(theta))),D1=scale(add(W1,scale(prod(h.V,g,W1,g,f.V),-1)),1/(2*(h.w+f.w)));
for(let mu=0;mu<4;mu++){let T=prod(basis(1<<mu),h.Dinv,D1,f.Dinv)[0].map(x=>4*x),dd=h.r.reduce((s,x,i)=>s+x*f.r[i],0),exact=4/(h.w+f.w)*(Math.cos(theta)*((1+dd)*(mu==nu?1:0)-h.r[nu]*f.r[mu]-f.r[nu]*h.r[mu])-Math.sin(theta)*(h.r[mu]+f.r[mu]));peak=Math.max(peak,Math.abs(T[0]-exact),Math.abs(T[1]));tests++}}}
if(peak>1e-9)throw Error('FAIL '+peak);console.log('PASS',tests,peak);
