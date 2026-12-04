// Compact Fourier reference arithmetic adapted from check_ward_heavy_six_diagonal_clock_search.mjs.
function verify(period){
const N=period,prec=48,S=10n**BigInt(prec),iv=(a,b=a)=>[a,b], cn=(a)=>iv(BigInt(a)*S),unit=iv(-1n,1n);
const fd=(a,b)=>{if(b<0n)return fd(-a,-b);let q=a/b;if(a%b<0n)q--;return q}, cd=(a,b)=>-fd(-a,b);
const min=a=>a.reduce((x,y)=>x<y?x:y),max=a=>a.reduce((x,y)=>x>y?x:y);
const lo=(a,b)=>iv(fd(a*S,b),cd(a*S,b)),add=(a,b)=>iv(a[0]+b[0],a[1]+b[1]),neg=a=>iv(-a[1],-a[0]),sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{let c=a.flatMap(x=>b.map(y=>x*y));return iv(fd(min(c),S),cd(max(c),S))};
const sc=(a,k)=>{k=BigInt(k);return k>=0n?iv(k*a[0],k*a[1]):iv(k*a[1],k*a[0])};
const ldiv=(a,k)=>iv(fd(a[0],BigInt(k)),cd(a[1],BigInt(k)));
const div=(a,b)=>{if(b[0]<=0n)throw Error('nonpositive physical Fourier denominator');let q=a.flatMap(x=>b.map(y=>lo(x,y)));return iv(min(q.map(x=>x[0])),max(q.map(x=>x[1])))};
function atan(q){let a=cn(0);for(let j=0;j<45;j++)a=add(a,lo((-1n)**BigInt(j),(2n*BigInt(j)+1n)*(BigInt(q)**BigInt(2*j+1))));return add(a,unit)}
const pi=sub(sc(atan(5),16),sc(atan(239),4));
function trigSeries(x,odd){let sum=odd?x:cn(1),u=sum,square=neg(mul(x,x));for(let k=1;k<=45;k++){let a=2*k+odd;u=ldiv(mul(u,square),a*(a-1));sum=add(sum,u)}return add(sum,unit)}
const sg=k=>k<0?-1:1;
function trig(n,odd){n=((n%(2*N))+2*N)%(2*N);let s=1;if(n>N){n=2*N-n;if(odd)s=-s;}if(n>N/2){n=N-n;if(!odd)s=-s;}return sc(trigSeries(ldiv(sc(pi,n),N),odd),s)}
const cs=Array.from({length:2*N},(_,i)=>trig(i,0)),sn=Array.from({length:2*N},(_,i)=>trig(i,1));
const Cs=k=>cs[((k%(2*N))+2*N)%(2*N)],Sn=k=>sn[((k%(2*N))+2*N)%(2*N)];





const one=cn(1),two=cn(2),half=lo(1n,2n),three=cn(3),zero=cn(0);
const floorSqrt=n=>{if(n<0n)throw Error('sqrt negative');if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){let y=(x+n/x)>>1n;if(y>=x)return x;x=y;}};
const root=x=>iv(floorSqrt(x[0]*S),floorSqrt(x[1]*S)+1n);
const pow=(x,n)=>{let y=one;while(n){if(n&1)y=mul(y,x);x=mul(x,x);n>>=1;}return y};
const first=N/3-1,hmax=Math.floor((N-2*first-2)/2),selectedH=N===39?6:5,clocks=[first,first+2*selectedH];
const norms=Array.from({length:2},()=>clocks.map(()=>[zero,zero]));
const w=Array.from({length:Math.floor(N/2)+1},(_,i)=>sub(one,Cs(2*i))); let count=0;
for(let i=0;i<w.length;i++)for(let j=i;j<w.length;j++)for(let k=j;k<w.length;k++){
 const ids=[i,j,k], mult=(i===k?1:(i===j||j===k?3:6))*ids.reduce((a,v)=>a*(v===0||2*v===N?1:2),1);
 count+=mult;
 if(i===0&&k===0){
   for(let t=0;t<clocks.length;t++){
     const lag=clocks[t], z=[lag,N-lag].map(p=>div(sc(pow(half,p),6),sc(add(one,pow(half,N)),N)));
     for(let s=0;s<2;s++)norms[s][t]=[ldiv(sc(z[s],2),3),ldiv(z[1-s],3)];
   }
   continue;
 }
 const y=ids.map(a=>w[a]),rp=y.reduce(add,zero),a=add(half,rp);
 const ep=div(add(mul(sub(a,one),sub(a,one)),y.map(v=>mul(v,sub(two,v))).reduce(add,zero)),sc(a,2));
 const sf=root(mul(ep,add(two,ep))), ef=add(add(one,ep),sf);
 const spin=div(sub(sub(a,one),ep),sf);
 const sg=root(mul(rp,add(two,rp))), eg=add(add(one,rp),sg);
 const co=y.map(v=>sub(one,ldiv(v,2)));
 const E=mul(add(one,ldiv(rp,2)),y.map((v,j)=>sc(mul(co[j],sub(rp,v)),2)).reduce(add,zero));
 const B=[[0,1],[0,2],[1,2]].map(([i,j])=>sc(mul(mul(co[i],co[j]),add(y[i],y[j])),2)).reduce(add,zero);
 const ri=div(one,ef), rj=div(one,eg);
 const pref=div(cn(mult),sc(mul(mul(a,sg),mul(add(one,pow(ri,N)),sub(one,pow(rj,N)))),4));
 for(let t=0;t<clocks.length;t++){
   const lag=clocks[t],com=mul(pref,add(pow(rj,lag),pow(rj,N-lag))), fw=pow(ri,lag),rv=pow(ri,N-lag);
   for(let s=0;s<2;s++){
     const u=add(one,sc(spin,1-2*s)),v=sub(one,sc(spin,1-2*s));
     const rd=[mul(mul(com,E),add(mul(v,fw),mul(u,rv))),mul(mul(com,B),add(mul(u,fw),mul(v,rv)))];
     norms[s][t]=norms[s][t].map((a,i)=>add(a,rd[i]));
   }
 }
}

if(count!==N**3)throw Error('mesh size');
const ratio=norms.map(([a,...b],i)=>[div(a[1-i],a[i]),...b.map(c=>div(c[i],a[i]))]);
const nth=(a,n)=>{
 const e=BigInt(n);
 function rt(y){const target=y*S**(e-1n);let l=0n,h=y+S+1n;while(l+1n<h){const k=(l+h)>>1n;if(k**e<=target)l=k;else h=k;}return l;}
 return iv(rt(a[0]),rt(a[1])+1n);
};
const pos=(a)=>iv(a[0]>0n?a[0]:0n,a[1]>0n?a[1]:0n);
function orient(h,dist){
 const den=N-2*first-2*h, see=[];
 for(let i=0;i<2;i++){
  const r2=mul(dist,ratio[i][0]),r=root(r2), s=nth(mul(dist,ratio[i][1]),h);
  const D=sub(one,s);
  if(D[0]<=0n)throw Error("s must be <1");
  const e=mul(mul(dist,ratio[1-i][1]),mul(cn(2),div(norms[1-i][0][1-i],norms[i][0][i])));
  const T=nth(mul(pow(e,2),pow(r2,den-2)),den);
  const y=sub(D,r2), p=pos(sub(sc(r,2),D));
  const F=sub(mul(D,sub(one,sc(r,2))),ldiv(mul(p,p),2));
  const x=add(sub(F,T),r2);
  const z=pos(sub(r,D)), H=sub(sc(mul(D,sub(one,r)),2),mul(z,z));
  const K=root(add(one,mul(s,s))), w=pos(sub(r,ldiv(K,2)));
  const J=sc(add(add(sub(mul(K,r),r2),mul(w,w)),T),2);
  see.push({x,y,H,J});
 }
 const [p,m]=see;
 const balance=div(p.H,m.J);
 return {p,m,balance};
}
const {p,m}=orient(selectedH,cn(3));
if([p.x,p.y,m.x,m.y].some(z=>z[0]<=0n))throw Error("positive determinant factors");
const pMargin=ldiv(add(mul(p.x,m.y),mul(m.x,p.y)),4);
const deltaMargin=ldiv(sub(p.H,mul(lo(5n,4n),m.J)),2);
if(pMargin[0]<=lo(6n,100n)[1]||deltaMargin[0]<=lo(1n,25n)[1])
 throw Error("joint threshold failed N="+N+" "+JSON.stringify([pMargin,deltaMargin].map(z=>String(z[0]))));
console.log({N,P:Number(pMargin[0])/Number(S),delta:Number(deltaMargin[0])/Number(S)});
}
for(let n=36;n<=93;n+=3)verify(n);

// Uniform tail: 2/den <=1/15, use the pre-existing full compact ratio envelopes.
const pow=(a,b)=>a**BigInt(b);
if(2n*47148n>=95000n || 2n*66267n>=133000n)throw Error("ratio table");
if(pow(365n,2)<133000n||pow(309n,2)<95000n||pow(1065n,2)<1000000n+pow(365n,2))throw Error("root bounds");
if(399n*pow(95n,14)>=pow(106n,15))throw Error("tail interpolation");
if(2n*309n>=635n)throw Error("tail cross correction");
const den=1000000n;
const X=635n*(1000n-2n*309n)+(95n-106n)*1000n,Y=(635n-95n)*1000n;
const H=2n*635n*(1000n-309n),J=2n*(309n*1065n+(106n-95n)*1000n);
if(X*Y*100n<=den*den*12n)throw Error("tail P margin");
if((4n*H-5n*J)*1000n<=8n*den*13n)throw Error("tail delta margin");
console.log({tail:true, P:Number(X*Y)/(2*Number(den)**2),delta:Number(4n*H-5n*J)/(8*Number(den))}); 
