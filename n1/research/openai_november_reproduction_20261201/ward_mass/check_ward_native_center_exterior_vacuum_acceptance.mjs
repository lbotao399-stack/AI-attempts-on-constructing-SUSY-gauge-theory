// Standalone Node replay: heavy N36 signed vacuum on a nonflat fundamental one-link conditional.
const N=36,S=10n**72n,iv=(a,b=a)=>[a,b], cn=(a)=>iv(BigInt(a)*S),unit=iv(-1n,1n);
const fd=(a,b)=>{if(b<0n)return fd(-a,-b);let q=a/b;if(a%b<0n)q--;return q}, cd=(a,b)=>-fd(-a,b);
const min=a=>a.reduce((x,y)=>x<y?x:y),max=a=>a.reduce((x,y)=>x>y?x:y);
const lo=(a,b)=>iv(fd(a*S,b),cd(a*S,b)),add=(a,b)=>iv(a[0]+b[0],a[1]+b[1]),neg=a=>iv(-a[1],-a[0]),sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{let c=a.flatMap(x=>b.map(y=>x*y));return iv(fd(min(c),S),cd(max(c),S))};
const sc=(a,k)=>{k=BigInt(k);return k>=0n?iv(k*a[0],k*a[1]):iv(k*a[1],k*a[0])};
const ldiv=(a,k)=>iv(fd(a[0],BigInt(k)),cd(a[1],BigInt(k)));
const div=(a,b)=>{if(b[0]<=0n)throw Error('nonpositive physical Fourier denominator');let q=a.flatMap(x=>b.map(y=>lo(x,y)));return iv(min(q.map(x=>x[0])),max(q.map(x=>x[1])))};
function atan(q){let a=cn(0);for(let j=0;j<65;j++)a=add(a,lo((-1n)**BigInt(j),(2n*BigInt(j)+1n)*(BigInt(q)**BigInt(2*j+1))));return add(a,unit)}
const pi=sub(sc(atan(5),16),sc(atan(239),4));
function trigSeries(x,odd){let sum=odd?x:cn(1),u=sum,square=neg(mul(x,x));for(let k=1;k<=65;k++){let a=2*k+odd;u=ldiv(mul(u,square),a*(a-1));sum=add(sum,u)}return add(sum,unit)}
const sg=k=>k<0?-1:1;
function trig(n,odd){n=((n%(2*N))+2*N)%(2*N);let s=1;if(n>N){n=2*N-n;if(odd)s=-s;}if(n>N/2){n=N-n;if(!odd)s=-s;}return sc(trigSeries(ldiv(sc(pi,n),N),odd),s)}
const cs=Array.from({length:2*N},(_,i)=>trig(i,0)),sn=Array.from({length:2*N},(_,i)=>trig(i,1));
const Cs=k=>cs[((k%(2*N))+2*N)%(2*N)],Sn=k=>sn[((k%(2*N))+2*N)%(2*N)];

function isqrt(x){if(x<0n)throw Error("sqrt negative");if(x<2n)return x; let g=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let h=(g+x/g)/2n;if(h>=g)return g;g=h}}
function sqrt(a){let l=isqrt(a[0]*S),h=isqrt(a[1]*S);return iv(l,h+1n)}
const pow=(a,n)=>{let z=cn(1);while(n>0){if(n%2)z=mul(z,a);a=mul(a,a);n=Math.floor(n/2)}return z};
const zero=()=>cn(0);
const tset=[0],xset=[-1,0,1];
let kern=Object.fromEntries(tset.flatMap(t=>xset.map(x=>[[t,x],Array.from({length:4},zero)])));
let neutral=Object.fromEntries([11,12,13].map(t=>[t,Array.from({length:5},zero)]));
const nodes=Array.from({length:19},(_,n)=>[Cs(2*n),Sn(2*n),n===0||n===18?1:2]);
for(const [c1,s1,w1] of nodes)for(const [c2,s2,w2] of nodes)for(const [c3,s3,w3] of nodes){
 const s12=mul(s1,s1), st=add(mul(s2,s2),mul(s3,s3)), w=sub(lo(7n,2n),add(add(c1,c2),c3)), ww=add(add(add(mul(w,w),cn(1)),s12),st);
 const z=sqrt(sub(mul(ww,ww),sc(mul(w,w),4)));
 const r=div(sc(w,2),add(ww,z));
 const denominator=mul(z,add(cn(1),pow(r,36)));
 const H=(t)=> {let n=Math.floor(t/36);let k=t-n*36; return sc(div(sub(pow(r,k),pow(r,36-k)),denominator),n%2?-1:1)};
 const wt=w1*w2*w3;
 for(const t of tset){
  const y=H(t),up=H(t+1),dn=H(t-1);
  const a=sub(mul(w,y),ldiv(add(up,dn),2)),b=ldiv(sub(dn,up),2),f=mul(s12,y);
  for(const x of xset){let k=kern[[t,x]];const cos=x===0?cn(1):c1;
   k[0]=add(k[0],sc(mul(add(a,b),cos),wt));
   k[1]=add(k[1],sc(mul(sub(a,b),cos),wt));
   k[2]=add(k[2],sc(f,x*wt)); k[3]=add(k[3],sc(mul(mul(st,y),cos),wt));
  }
  if(t>=11){const np=sc(add(cn(1),c1),2), mr=mul(np,st);
   for(const [i,v] of [mul(sub(a,b),np),mul(add(a,b),mr),mul(sub(a,b),mr),mul(add(a,b),np),mul(y,mr)].entries())neutral[t][i]=add(neutral[t][i],sc(v,wt));
  }
 }
}

const site=[[0,0],[0,1]];
const inv=(a,b)=>{const [t,x]=a,[s,y]=b; const [gp,gm,g1]=kern[[t-s,x-y]].map(e=>ldiv(e,36**3));return [[gp,g1],[g1,gm]]};
const dim=12;
const I=i=>[Math.floor(i/6),Math.floor(i/3)%2,i%3];
const delta=lo(1n,10n**17n)[1];
const vctr=lo(40n,401n);
const field=(a,b,box=true)=>[a,b].map(x=>[0,1,2].map(j=>{const base=x===j?vctr:zero();return box?[base[0]-delta,base[1]+delta]:base;}));
const sqnorm=p=>p.map(x=>mul(x,x)).reduce(add);
const prep=p=>({p,r:sqnorm(p),s:sqrt(sub(cn(1),sqnorm(p)))});
const rot=(u,c,d,v)=>{
 const {p,r,s}=u;
 let m=sc(sub(mul(p[c],p[d]),c===d?r:zero()),2);
 if(c!==d){const a=3-c-d;m=add(m,sc(mul(s,p[a]),(c===(a+2)%3?1:-1)*v*2));}
 return m;
};
const sum=(n,f)=>Array.from({length:n},(_,i)=>f(i)).reduce(add,zero());
const transverse=(a,b)=>{const [t,x]=a,[s,y]=b;return ldiv(kern[[t-s,x-y]][3],36**3);};
const tv=(axes,mag,i,u,c,j,w,d)=>{
 const b=j^1;
 const row=mag?Array.from({length:2},(_,z)=>sc(transverse(i,site[b]),z===1-u?2:0)):inv(i,site[b])[u];
 return mul(neg(ldiv(sum(2,z=>sc(row[z],z===w?1:j%2?-1:1)),2)),rot(axes[j>>1],c,d,j%2?1:-1));
};


const one=cn(1), plus=a=>a.reduce(add,zero());
function sea(x){
 const ax=[{p:[sqrt(sub(one,x)),zero(),zero()],r:sub(one,x),s:sqrt(x)}];
 const M=Array.from({length:dim},(_,i)=>Array.from({length:dim},(_,j)=>{
  let [a,u,c]=I(i),[b,w,d]=I(j);
  return add(cn(i===j?1:0),tv(ax,0,site[a],u,c,b,w,d));
 }));
 let p=one;
 for(let i=0;i<dim;i++){
  if(M[i][i][0]<S/10n)throw Error("pivot");
  p=mul(p,M[i][i]);
  for(let j=i+1;j<dim;j++){
   let f=div(neg(M[j][i]),M[i][i]);
   for(let k=i+1;k<dim;k++)M[j][k]=add(M[j][k],mul(f,M[i][k]));
  }
 }
 return p;
}
const Pmul=(a,b)=>Array.from({length:a.length+b.length-1},(_,i)=>plus(a.map((v,j)=>i-j>=0&&i-j<b.length?mul(v,b[i-j]):zero())));
const evalp=(p,x)=>p.reduceRight((z,v)=>add(mul(z,x),v),zero());
const shifted=[-4,-3,-2,-1,0]; // u=x-1; interpolate polynomial at u=j/4.
let p=Array.from({length:5},zero);
for(const k of shifted){
 let basis=[one],den=one;
 for(const j of shifted) if(j!==k){basis=Pmul(basis,[lo(BigInt(-j),4n),one]);den=mul(den,lo(BigInt(k-j),4n));}
 let val=sea(lo(BigInt(k+4),4n));
 const w=den[0]>0n?div(val,den):neg(div(val,neg(den)));
 p=p.map((v,i)=>add(v,mul(w,basis[i])));
}
const independentX=lo(7n,13n);
const independent=sea(independentX), rep=evalp(p,sub(independentX,one));
if(rep[0]>independent[1]||rep[1]<independent[0])throw Error('independent radial check');
function logatanh(x){let z=zero(),term=x;for(let k=0;k<90;k++){z=add(z,ldiv(term,2*k+1));term=mul(term,mul(x,x));}return add(sc(z,2),iv(0n,4n));}
const H=sc(add(logatanh(lo(1n,5n)),sc(logatanh(lo(1n,3n)),2)),32);
const J=[one];for(let n=0;n<200;n++)J.push(ldiv(sc(J.at(-1),2*n+1),2*(n+2)));
function radial(H,deg){
 if(H[1]>=58n*S)throw Error('unexpected staple');
 const n=344, e=[one];
 for(let j=1;j<=n+1;j++)e.push(ldiv(mul(e.at(-1),H),j));
 const tail=iv(0n,2n*e[n+1][1]), expNeg=div(one,add(plus(e.slice(0,n+1)),tail));
 return Array.from({length:deg+1},(_,k)=>mul(expNeg,add(plus(e.slice(0,n+1).flatMap((v,j)=>j%2?[]:[mul(v,J[k+j/2])])),tail)));
}
const M=radial(H,16), half=radial(ldiv(H,2),0)[0];
const radius=plus(p.slice(1).map(v=>iv(0n,max([v[1],-v[0]]))));
const B=iv(p[0][1]+radius[1]); // padded envelope prior to half staple rejection
const lower=p[0][0]-radius[1];
const binom=(n,k)=>k<0||k>n?0:k===0?1:(n*binom(n-1,k-1))/k;
const shiftMoment=j=>plus(M.slice(0,j+1).map((v,k)=>sc(v,(-1)**(j-k)*binom(j,k))));
const integrate=poly=>plus(poly.map((v,j)=>mul(v,shiftMoment(j))));
const etaVac=div(integrate(p),mul(B,half));
const p2=Pmul(p,p),p4=Pmul(p2,p2);
const a=div(integrate(p2),mul(mul(B,B),M[0])),b=div(integrate(p4),mul(pow(B,4),M[0]));
const zlo=div(mul(a,sqrt(a)),sqrt(b));
const f=sqrt(div(sub(a,b),sub(one,a)));
const zhi=div(add(a,f),add(one,f));
const zRatio=div(M[0],half);
const bounds=[mul(zRatio,zlo),mul(zRatio,zhi)];
const dis=v=>v.map(x=>Number(x)/Number(S));
const between=(x,l,h,d)=>{if(x[0]*BigInt(d)<=BigInt(l)*S||x[1]*BigInt(d)>=BigInt(h)*S)throw Error('directed acceptance interval');};
between(etaVac,27885742884n,27885742885n,10n**11n);
between(bounds[0],27881635275n,27881635276n,10n**11n);
between(bounds[1],27886077566n,27886077567n,10n**11n);
if(lower*1000n<=739n*S||bounds[0][0]>etaVac[0]||bounds[1][1]<etaVac[1])throw Error('acceptance screen failed');
console.log({p:p.map(dis),B:dis(B),minimum:Number(lower)/Number(S),etaVac:dis(etaVac),a:dis(a),b:dis(b),zlo:dis(bounds[0]),zhi:dis(bounds[1]),HS:dis(H)});
