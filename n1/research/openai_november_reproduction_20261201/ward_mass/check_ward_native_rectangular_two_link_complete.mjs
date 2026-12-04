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


const one=cn(1),two=cn(2),half=lo(1n,2n),Z=cn(0),Nt=38;
const abs=a=>max([a[1],-a[0]]);
const isqrt=n=>{if(n<0n)throw Error("negative root");if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const y=(x+n/x)>>1n;if(y>=x)return x;x=y;}};
const rt=x=>iv(isqrt(max([0n,x[0]])*S),1n+isqrt(x[1]*S));
const pow=(a,n)=>{let b=one;while(n){if(n&1)b=mul(a,b);a=mul(a,a);n>>=1;}return b;};
const D=Array.from({length:4},()=>[Z,Z,Z,Z]);const tails=[Z,Z,Z], sq=x=>mul(x,x);
for(let i=0;i<19;i++)for(let j=0;j<19;j++)for(let k=j;k<19;k++){
 const [x,y,z]=[nodes[i],nodes[j],nodes[k]], mm=x.w*y.w*z.w*(j===k?1:2);
 const a=sub(lo(7n,2n),add(add(x.c,y.c),z.c)), sp=add(add(x.s,y.s),z.s), aa=sq(a);
 const cf=div(add(add(aa,one),sp),sc(a,2)), kap=div(one,add(cf,rt(sub(sq(cf),one)))), w=div(one,mul(a,sub(one,pow(kap,Nt))));
 for(let h=12;h<=14;h++)tails[h-12]=add(tails[h-12],sc(sq(mul(w,add(pow(kap,h),pow(kap,Nt-h)))),mm));
 for(let p=1;p<Nt;p+=2){
   const t=tr(p,Nt,0), st=sq(tr(p,Nt,1)), a4=sub(a,t);
   const den=div(cn(2*mm),add(add(sq(a4),sp),st));
   for(let h=0;h<=1;h++)for(let m=0;m<=1;m++){
    const row=D[2*h+m],cx=h?x.c:one, ct=m?t:one, c=mul(cx,ct);
    row[0]=add(row[0],mul(mul(den,c),a4));
    if(h)row[1]=add(row[1],mul(den,mul(x.s,ct))); 
    if(m)row[2]=add(row[2],mul(den,mul(st,cx)));
    row[3]=add(row[3],mul(den,c));
   }
 }
}
for(const row of D)for(let i=0;i<4;i++)row[i]=ldiv(row[i],Nt*n3);
const t=tails.map(x=>rt(ldiv(sc(x,2),n3)));
const norm=row=>add(iv(abs(row[0])),rt(add(sq(row[1]),sq(row[2]))));
const ws=lo(80n,401n), gram=iv(abs(D[0][3])+abs(D[2][3])), dg=mul(gram,div(ws,sub(one,sc(ws,2))));
const on=add(add(norm(D[0]),norm(D[2])),dg),off=add(add(norm(D[1]),norm(D[3])),dg);
const ck=(a,b)=>{if(a[1]>=b[0])throw Error("bound "+a+" >= "+b)};
ck(on,lo(37n,100n)); ck(off,lo(15n,100n));
for(const [i,y] of [23,11,5].entries())ck(t[i],lo(BigInt(y),1000000n));
const product=mul(rt(add(sq(t[2]),sq(t[1]))),rt(add(sq(t[0]),sq(t[1]))));
const err=ldiv(mul(sc(sq(lo(40n,401n)),12),product),n3);
ck(err,lo(1n,10n**15n));
const fmt=a=>a.map(x=>Number(x)/Number(S));console.log({on:fmt(on),off:fmt(off),projected:t.map(fmt),bbError:fmt(err)});
