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

function run(Nt,periodic,k){
 const q=BigInt(k), n=q*q+1n, es=lo(2n*q,n), ec=lo(q*q-1n,n),ds=sc(mul(es,ec),2),dc=sc(mul(es,es),2),mag=mul(es,es);
 let pf=cn(1), r=Array.from({length:3},()=>[cn(0),cn(0)]);
 for(let f=periodic?0:1;f<=Nt;f+=2){
  const co=tr(f,Nt,0),si=tr(f,Nt,1),si2=mul(si,si),ts=[11,12,13].map(h=>[tr(h*f,Nt,0),tr(h*f,Nt,1)]);
  const mult=f===0||f===Nt?1:2;
  let A=cn(0),B=cn(0),X=cn(0),Y=cn(0);
  for(let i=0;i<19;i++)for(let j=0;j<19;j++)for(let k=j;k<19;k++){
   const [x,y,z]=[nodes[i],nodes[j],nodes[k]],a=sub(lo(7n,2n),add(add(x.c,y.c),add(z.c,co)));
   const inv=div(cn(x.w*y.w*z.w*(j===k?1:2)),add(add(add(mul(a,a),x.s),add(y.s,z.s)),si2));
   const w=mul(inv,mul(sc(add(cn(1),x.c),2),add(y.s,z.s)));
   A=add(A,mul(inv,sub(mul(a,x.c),x.s)));B=add(B,mul(inv,si));X=add(X,mul(w,a));Y=add(Y,mul(w,si));
  }
  A=ldiv(A,n3);B=ldiv(B,n3);
  const x=add(cn(1),mul(A,dc)),y=mul(A,ds),a=add(add(mul(x,x),mul(y,y)),mul(mul(B,B),add(mul(dc,dc),mul(ds,ds))));
  for(let z=0;z<mult*2;z++)pf=mul(pf,a);
  r=r.map((v,h)=>[add(v[0],sc(mul(ts[h][0],X),mult)),add(v[1],sc(mul(ts[h][1],Y),mult))]);
 }
 return [pf,r.map(v=>[1,-1].map(s=>ldiv(mul(mag,add(v[0],sc(v[1],s))),2*Nt*n3*n3)))];
}
const out=v=>v.map(x=>Number(x)/Number(S));

for(const Nt of [36,38])for(const k of [20,40]){
 const [pf,rows]=run(Nt,false,k),q=lo(1n,BigInt(k*k+1));
 const threshold=lo(1n,500n), mask=q[0]>threshold[1]?1:q[1]<threshold[0]?0:-1;
 if(mask!==(k===20?1:0)||pf[0]<=0n||rows[1][0][0]<=0n||rows[1][1][1]>=0n)throw Error("native selected mask/sea/BB");
 if(Nt===36&&k===20){
 const overlaps=(a,b)=>a[0]<=b[1]&&b[0]<=a[1];
 if(!overlaps(pf,[932414494332955315530801886387800297506590382341n,932414494332955315530801886387800297506590398716n])||!overlaps(rows[1][0],[132140727571882629772585284062661234n,132140727571882629772585284062661235n])||!overlaps(rows[1][1],[-225399219722651401424999460141976787n,-225399219722651401424999460141976786n]))throw Error('archived square-box or selected determinant mismatch');
 }
 if(k===20){
  const [pP,rP]=run(Nt,true,k);
  if(rP[1].some((v,i)=>!(v[1]<rows[1][i][0]||v[0]>rows[1][i][1]))) throw Error("wrong seam not separated");
  console.log({Nt,k,wrongTemporalSeamBB:rP[1].map(out),wrongTemporalSeamPf:out(pP)});
 }
 const rho=rows[1].map(v=>mul(v,pf));
 console.log({Ns,Nt,anglePythagorean:k,q:out(q),mask,pf:out(pf),BB:rows.map(v=>v.map(out)),oriented:rho.map(out),maskRead:rho.map(v=>out(sc(v,mask))),complementRead:rho.map(v=>out(sc(v,1-mask))),pfExact:pf.map(String),BB12Exact:rows[1].map(v=>v.map(String))});
}
