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




const Ns=36,n3=Ns**3;
const nodes=Array.from({length:19},(_,i)=>({c:Cs(2*i),s:mul(Sn(2*i),Sn(2*i)),w:i===0||i===18?1:2}));
function tr(k,n,sine){k=((k%(2*n))+2*n)%(2*n);let e=1;if(k>n){k=2*n-k;if(sine)e=-e;}if(k>n/2){k=n-k;if(!sine)e=-e;}return sc(trigSeries(ldiv(sc(pi,k),n),sine),e);}


const out=v=>v.map(x=>Number(x)/Number(S));
for(const Nt of [36,38]){
 let ts=[cn(0),cn(0),cn(0)];
 for(let f=1;f<Nt;f+=2){
  const co=tr(f,Nt,0),si=tr(f,Nt,1),si2=mul(si,si);
  let A=cn(0),C=cn(0);
  for(let i=0;i<19;i++)for(let j=0;j<19;j++)for(let k=j;k<19;k++){
   const [x,y,z]=[nodes[i],nodes[j],nodes[k]],a=sub(lo(7n,2n),add(add(x.c,y.c),add(z.c,co)));
   const inv=div(cn(2*x.w*y.w*z.w*(j===k?1:2)),add(add(add(mul(a,a),x.s),add(y.s,z.s)),si2));
   A=add(A,mul(inv,sub(mul(a,x.c),x.s))); C=add(C,mul(inv,si2));
  }
  ts=ts.map((v,i)=>add(v,[A,mul(co,A),C][i]));
 }
 ts=ts.map(v=>ldiv(v, Nt*n3));
 const aabs=z=>z[0]>-z[1]?z[1]:-z[0], [b0,b1,b2]=ts.map(aabs), wig=78n*S/1000n-b1;
 if(wig<=0n||b0*b0+b2*b2>=wig*wig)throw Error('strong compressed bound');
 const sum=ts.reduce((a,b)=>a+(b[0]>-b[1]?b[1]:-b[0]),0n);
 if(1000n*sum>=101n*S)throw Error('global sea cofactor not contractive');
 console.log({Nt,coef:ts.map(out),normUpper:Number(sum)/Number(S),intervals:ts.map(v=>v.map(String))});
}
const pow=(a,k)=>BigInt(a)**BigInt(k);
if(100n*pow(798,12)<=6n*pow(1000,12) || pow(1202,12)>=10n*pow(1000,12))throw Error('oriented Pf bounds');
if(9n*35n*6n*18000n<= 3n*10n*64n*10000n)throw Error('margin arithmetic');

if(100n*pow(844,12)<=13n*pow(1000,12) || pow(1156,12)>=6n*pow(1000,12))throw Error('sharpened Pf bounds');
