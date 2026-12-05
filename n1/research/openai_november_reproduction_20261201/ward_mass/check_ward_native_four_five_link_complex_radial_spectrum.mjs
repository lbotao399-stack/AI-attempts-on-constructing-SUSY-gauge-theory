const N=36,S=10n**120n,iv=(a,b=a)=>[a,b], cn=(a)=>iv(BigInt(a)*S),unit=iv(-1n,1n);
const fd=(a,b)=>{if(b<0n)return fd(-a,-b);let q=a/b;if(a%b<0n)q--;return q}, cd=(a,b)=>-fd(-a,b);
const min=a=>a.reduce((x,y)=>x<y?x:y),max=a=>a.reduce((x,y)=>x>y?x:y);
const lo=(a,b)=>iv(fd(a*S,b),cd(a*S,b)),add=(a,b)=>iv(a[0]+b[0],a[1]+b[1]),neg=a=>iv(-a[1],-a[0]),sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{const p=a[0]*b[0],q=a[0]*b[1],r=a[1]*b[0],t=a[1]*b[1],m0=p<q?p:q,m1=r<t?r:t,M0=p>q?p:q,M1=r>t?r:t;return iv(fd(m0<m1?m0:m1,S),cd(M0>M1?M0:M1,S));};
const sc=(a,k)=>{k=BigInt(k);return k>=0n?iv(k*a[0],k*a[1]):iv(k*a[1],k*a[0])};
const ldiv=(a,k)=>iv(fd(a[0],BigInt(k)),cd(a[1],BigInt(k)));
const div=(a,b)=>{if(b[0]<=0n)throw Error('nonpositive physical Fourier denominator');let q=a.flatMap(x=>b.map(y=>lo(x,y)));return iv(min(q.map(x=>x[0])),max(q.map(x=>x[1])))};
function atan(q){let a=cn(0);for(let j=0;j<96;j++)a=add(a,lo((-1n)**BigInt(j),(2n*BigInt(j)+1n)*(BigInt(q)**BigInt(2*j+1))));return add(a,unit)}
const pi=sub(sc(atan(5),16),sc(atan(239),4));
function trigSeries(x,odd){let sum=odd?x:cn(1),u=sum,square=neg(mul(x,x));for(let k=1;k<=65;k++){let a=2*k+odd;u=ldiv(mul(u,square),a*(a-1));sum=add(sum,u)}return add(sum,unit)}
const sg=k=>k<0?-1:1;
function trig(n,odd){n=((n%(2*N))+2*N)%(2*N);let s=1;if(n>N){n=2*N-n;if(odd)s=-s;}if(n>N/2){n=N-n;if(!odd)s=-s;}return sc(trigSeries(ldiv(sc(pi,n),N),odd),s)}
const cs=Array.from({length:2*N},(_,i)=>trig(i,0)),sn=Array.from({length:2*N},(_,i)=>trig(i,1));
const Cs=k=>cs[((k%(2*N))+2*N)%(2*N)],Sn=k=>sn[((k%(2*N))+2*N)%(2*N)];

function isqrt(x){if(x<0n)throw Error("sqrt negative");if(x<2n)return x; let g=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let h=(g+x/g)/2n;if(h>=g)return g;g=h}}
function sqrt(a){let l=isqrt(a[0]*S),h=isqrt(a[1]*S);return iv(l,h+1n)}

const sp=Array.from({length:19},(_,i)=>[Cs(2*i),Sn(2*i),i===0||i===18?1:2]);
const tp=Array.from({length:18},(_,i)=>[Cs(2*i+1),Sn(2*i+1),2]);
const center=iv(lo(-3n,1000n)[0],lo(-7n,2500n)[1]),R=lo(801n,10000n);
function square(x){if(x[0]<=0n&&x[1]>=0n)return iv(0n,mul(x,x)[1]);return mul(x,x);}
const ss=[...sp,...tp].map(([c,s,w])=>[sub(cn(1),c),square(s),w]);
let g=cn(0),h=cn(0),minGap=cn(100), fixtures=0;
const sp2=ss.slice(0,19),tp2=ss.slice(19);
for(const [a,sa,u] of sp2)for(const [b,sb,v] of sp2)for(const [c,sc0,w] of sp2){
 const W=add(center,add(add(a,b),c)),q=add(add(sa,sb),sc0);
 for(const [d,sd,z] of tp2){
  const gap=sub(sqrt(add(square(add(W,d)),add(q,sd))),R);
  if(gap[0]<minGap[0])minGap=gap;
  const e=div(cn(1),gap),k=u*v*w*z;
  g=add(g,sc(e,k));h=add(h,sc(mul(e,e),k));fixtures++;
 }
}
g=ldiv(g,36**4);h=ldiv(h,36**4);
if(g[1]>=lo(7n,25n)[0]||h[1]>=lo(3n,25n)[0]||minGap[0]<=lo(7n,1000n)[1])throw Error("AP Fourier averaged bound");
console.log({fixtures, g:g.map(x=>Number(x)/Number(S)),h:h.map(x=>Number(x)/Number(S)),gap:Number(minGap[0])/Number(S)});
