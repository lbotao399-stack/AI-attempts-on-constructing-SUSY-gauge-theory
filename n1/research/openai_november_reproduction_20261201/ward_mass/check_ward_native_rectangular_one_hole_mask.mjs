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
 const ab=[];
 const q=BigInt(k), n=q*q+1n, es=lo(2n*q,n), ec=lo(q*q-1n,n),ds=sc(mul(es,ec),2),dc=sc(mul(es,es),2),mag=mul(es,es);
 let invRe=cn(0), invIm=cn(0); let pf=cn(1), r=Array.from({length:3},()=>[cn(0),cn(0)]);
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
  A=ldiv(A,n3);B=ldiv(B,n3); ab.push([f,Number(A[0])/Number(S),Number(B[0])/Number(S)]);
  const x=add(cn(1),mul(A,dc)),y=mul(A,ds),a=add(add(mul(x,x),mul(y,y)),mul(mul(B,B),add(mul(dc,dc),mul(ds,ds))));
  invRe=add(invRe,sc(div(x,a),mult)); invIm=add(invIm,sc(div(y,a),mult)); for(let z=0;z<mult*2;z++)pf=mul(pf,a);
  r=r.map((v,h)=>[add(v[0],sc(mul(ts[h][0],X),mult)),add(v[1],sc(mul(ts[h][1],Y),mult))]);
 }
 const ir=ldiv(invRe,Nt), ii=ldiv(invIm,Nt), m2=add(mul(ir,ir),mul(ii,ii)); return [pf,r.map(v=>[1,-1].map(s=>ldiv(mul(mag,add(v[0],sc(v[1],s))),2*Nt*n3*n3))),mul(pf,mul(m2,m2)),ab];
}
const out=v=>v.map(x=>Number(x)/Number(S));




function directSelected(Nt,hole,ab){
 const k=20,q=k*k+1,c=[2*(2*k/q)**2,-2*(2*k/q)*((k*k-1)/q)];
 const cm=([a,b],[x,y])=>[a*x-b*y,a*y+b*x], ca=([a,b],[x,y])=>[a+x,b+y], cs=([a,b],[x,y])=>[a-x,b-y], cc=([a,b])=>[a,-b], norm=([a,b])=>a*a+b*b, cd=(x,y)=>cm(x,cc(y)).map(a=>a/norm(y));
 const blocks={};
 for(let dt=1-Nt;dt<Nt;dt++) {
  let x=0,y=0;
  for(const [f,a,b] of ab){const w=f*Math.PI/Nt;x+=2*a*Math.cos(w*dt)/Nt;y+=2*b*Math.sin(w*dt)/Nt;}
  blocks[dt]=[x,y];
 }
 const D=Array.from({length:2*Nt},(_,i)=>Array.from({length:2*Nt},(_,j)=>{
  const it=i>>1,jt=j>>1,[x,y]=blocks[it-jt],v=it===hole?[0,0]:cm(i&1?cc(c):c,[(i&1)===(j&1)?x:y,0]);
  return i===j?ca([1,0],v):v;
 }));
 let determinant=[1,0];
 for(let i=0;i<D.length;i++){
  if(norm(D[i][i])<0.4)throw Error("dense independent replay unsafe pivot");
  determinant=cm(determinant,D[i][i]);
  for(let j=i+1;j<D.length;j++){
   const r=cd(D[j][i],D[i][i]);
   for(let k=i+1;k<D.length;k++)D[j][k]=cs(D[j][k],cm(r,D[i][k]));
  }
 }
 if(Math.abs(determinant[1])>1e-12) throw Error("charged determinant not real");
 return determinant[0]**2;
}
for(const Nt of [36,38]){
 const [pf,rows,hole,ab]=run(Nt,false,20), cut=lo(1n,500n), q20=lo(1n,401n);
 if(hole[0]<=0n||hole[0]<=pf[1]||rows[1][0][0]<=0n||rows[1][1][1]>=0n||q20[0]<=cut[1]||8n*40n>=401n)throw Error("one-hole signed native data");
 const marked=rows[1].map(x=>mul(x,hole));
 const correct=(Nt+16)/2+0; // centers 14 and 2, longer arc pads by two steps
 if(correct!==(Nt===36?26:27))throw Error("original physical clock");
 for(const h of [26,27]){
  const mask=s=>s===h?0:1;
  if(Math.abs(directSelected(Nt,h,ab)-Number(hole[0])/Number(S))>2e-13)throw Error('independent dense time replay disagrees');
  const trueMasked=marked.map(x=>sc(x,mask(correct)));
  const wrongMasked=marked.map(x=>sc(x,mask(correct===26?27:26)));
  const complement=marked.map(x=>sc(x,1-mask(correct)));
  if(!trueMasked.every((x,i)=>x[1]<wrongMasked[i][0]||x[0]>wrongMasked[i][1])||String(wrongMasked)!==String(complement))throw Error("incorrect midpoint not discriminated");
  console.log({Nt,h,correct,mask:mask(correct),wrongMask:1-mask(correct),pf:hole.map(String),unmasked:marked.map(x=>x.map(String)),masked:trueMasked.map(x=>x.map(String)),wrongMasked:wrongMasked.map(x=>x.map(String))});
 }
}
