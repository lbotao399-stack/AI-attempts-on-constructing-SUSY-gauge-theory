const N=36,S=10n**48n,iv=(a,b=a)=>[a,b], cn=(a)=>iv(BigInt(a)*S),unit=iv(-1n,1n);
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
const nodes=Array.from({length:N/2+1},(_,i)=>[sub(cn(1),Cs(2*i)),mul(Sn(2*i),Sn(2*i)),i===0||i===N/2?1:2]);
let AB=new Map();for(const n of [0,1,11,12,13])AB.set(n,[cn(0),cn(0)]);
for(let i=0;i<nodes.length;i++)for(let j=i;j<nodes.length;j++)for(let k=j;k<nodes.length;k++){
 const [a,b]=[0,1].map(s=>add(add(nodes[i][s],nodes[j][s]),nodes[k][s]));
 const wt=nodes[i][2]*nodes[j][2]*nodes[k][2]*(i===k?1:i===j||j===k?3:6);
 for(let f=1;f<2*N;f+=2){
 const aa=sub(add(a,sub(cn(1),Cs(f))),lo(1n,2n)); const b0=Sn(f);
 const dd=add(add(mul(aa,aa),mul(b0,b0)),b);
 const X=div(aa,dd),Y=div(b0,dd);
 for(const d of AB.keys()){const z=AB.get(d);z[0]=add(z[0],sc(mul(X,Cs(d*f)),wt));z[1]=add(z[1],sc(mul(Y,Sn(d*f)),wt));}
 }
}
for(const vals of AB.values()) for(let i=0;i<vals.length;i++)vals[i]=ldiv(vals[i],N**4);
const eye=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>i===j?1:0));
const g0=[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]], C=[[0,1,0,0],[-1,0,0,0],[0,0,0,-1],[0,0,1,0]];
const map=(n,m,f)=>Array.from({length:n},(_,i)=>Array.from({length:m},(_,j)=>f(i,j))), U=A=>A.map(r=>r.map(cn)), mm=(A,B)=>map(A.length,B[0].length,(i,j)=>A[0].reduce((z,a,k)=>add(z,mul(A[i][k],B[k][j])),cn(0))), ma=(A,B)=>map(A.length,A[0].length,(i,j)=>add(A[i][j],B[i][j])), msc=(A,k)=>A.map(r=>r.map(a=>sc(a,k))),tr=A=>A.reduce((z,a,i)=>add(z,a[i]),cn(0));
function invBlock(d){let s=1;while(d>N/2){d-=N;s=-s}while(d<-N/2){d+=N;s=-s}const [a,b]=AB.get(Math.abs(d));return msc(mm(map(4,4,(i,j)=>add(sc(a,eye[i][j]),sc(b,g0[i][j]*sg(d)))),U(C)),-s);}

// Two temporal links at a single spatial column: seam 35->0 and interior 11->12.
// In endpoint order (destination, origin), an AP seam variation carries
// -1 relative to the same oriented interior link.
const fw=mm(U(C),map(4,4,(i,j)=>lo(BigInt(eye[i][j]-g0[i][j]),2n)));
const rv=mm(U(C),map(4,4,(i,j)=>lo(BigInt(eye[i][j]+g0[i][j]),2n)));
const A=[0,35], B=[12,11];
const g8=(X,Y)=>map(8,8,(i,j)=>invBlock(X[i>>2]-Y[j>>2])[i%4][j%4]);
const deriv=(seam)=>map(8,8,(i,j)=>(i>>2)===(j>>2)?cn(0):sc(i<4?neg(rv[i%4][j%4]):fw[i%4][j%4],seam?1:-1));
const row8=(X)=>map(1,8,(i,j)=>invBlock(12-X[j>>2])[0][j%4]),col8=(X)=>map(8,1,(i,j)=>invBlock(X[i>>2])[i%4][1]);
const a=deriv(true),b=deriv(false);
const mprod=(...x)=>x.reduce((z,y)=>mm(z,y));
const ab=mprod(row8(A),a,g8(A,B),b,col8(B))[0][0];
const ba=mprod(row8(B),b,g8(B,A),a,col8(A))[0][0];
// n=e0 at seam; m=e1 at second link. m^T L_n L_m n = 1,
// m^T L_m L_n n = 0, where L_a v=a cross v.
if(ab[0]<=0n&&ab[1]>=0n)throw Error("zero mixed spin route");
for(const [k,v] of Object.entries({ab,ba}))console.log(k,v.map(String),v.map(x=>Number(x)/Number(S)));

const J0=invBlock(12)[0][1];
const vAB=tr(mprod(g8(B,A),a,g8(A,B),b));
const vTerm=ldiv(mul(J0,vAB),3);
const uTerm=ldiv(sc(ab,2),3);
const total=add(vTerm,uTerm);
if(total[0]<=0n&&total[1]>=0n)throw Error("indeterminate orientation-averaged lead");
for(const [k,v] of Object.entries({J0,vAB,vTerm,uTerm,total}))console.log(k,v.map(String),v.map(x=>Number(x)/Number(S)));
