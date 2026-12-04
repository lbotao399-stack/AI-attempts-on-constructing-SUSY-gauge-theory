const N=36,prec=48,S=10n**BigInt(prec),iv=(a,b=a)=>[a,b], cn=(a)=>iv(BigInt(a)*S),unit=iv(-1n,1n);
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
const norms=Array.from({length:2},()=>Array.from({length:2},()=>[zero,zero]));
const w=Array.from({length:19},(_,i)=>sub(one,Cs(2*i))); let count=0;
for(let i=0;i<19;i++)for(let j=i;j<19;j++)for(let k=j;k<19;k++){
 const ids=[i,j,k], mult=(i===k?1:(i===j||j===k?3:6))*ids.reduce((a,v)=>a*(v===0||v===18?1:2),1);
 count+=mult;
 if(i===0&&k===0){
   for(let t=0;t<2;t++){
     const lag=[11,15][t], z=[lag,36-lag].map(p=>div(sc(pow(half,p),6),sc(add(one,pow(half,36)),36)));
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
 const pref=div(cn(mult),sc(mul(mul(a,sg),mul(add(one,pow(ri,36)),sub(one,pow(rj,36)))),4));
 for(let t=0;t<2;t++){
   const lag=[11,15][t],com=mul(pref,add(pow(rj,lag),pow(rj,36-lag))), fw=pow(ri,lag),rv=pow(ri,36-lag);
   for(let s=0;s<2;s++){
     const u=add(one,sc(spin,1-2*s)),v=sub(one,sc(spin,1-2*s));
     const rd=[mul(mul(com,E),add(mul(v,fw),mul(u,rv))),mul(mul(com,B),add(mul(u,fw),mul(v,rv)))];
     norms[s][t]=norms[s][t].map((a,i)=>add(a,rd[i]));
   }
 }
}
if(count!==36**3)throw Error('mesh size');
const ratio=norms.map(([a,b],s)=>[div(a[1-s],a[s]),div(b[s],a[s])]);
console.log(ratio.map(p=>p.map(x=>x.map(y=>Number(y)/Number(S)))));
const n=lo(6n,5n);
const square=x=>mul(x,x);
const results=[];
for(let s=0;s<2;s++) {
 const r=root(mul(n,ratio[s][0])),u=root(mul(n,ratio[s][1])),g=root(div(n,ratio[1-s][1])), 
   x=sub(mul(sub(one,u),sub(one,sc(r,2))),mul(sub(g,one),square(r))),y=sub(sub(one,u),square(r));
 if(x[0]<=0n||y[0]<=0n||sub(sub(one,u),sc(r,2))[0]<=0n||g[0]<S)throw Error('no reduced certificate');
 results.push([x,y]);
 console.log({spin:s,x:x.map(v=>Number(v)/Number(S)),y:y.map(v=>Number(v)/Number(S))});
}

const margin=ldiv(add(mul(results[0][0],results[1][1]),mul(results[1][0],results[0][1])),4);
if(margin[0]<=lo(1n,20n)[1])throw Error('native signed margin');
console.log({margin:margin.map(String)});
