// Full discrete flat log-transfer scalar per coarse site; original L=3 column.
// Structural allowed AP regression, not a selected hierarchy or gauge average.
const buf=new ArrayBuffer(8),dv=new DataView(buf);
function up(x){if(Number.isNaN(x)||x===Infinity)return x;if(x===0)return Number.MIN_VALUE;dv.setFloat64(0,x);let b=dv.getBigUint64(0);dv.setBigUint64(0,x>0?b+1n:b-1n);return dv.getFloat64(0)}
const dn=x=>-up(-x);const I=x=>[x,x],A=(x,y)=>[dn(x[0]+y[0]),up(x[1]+y[1])],N=x=>[-x[1],-x[0]],S=(x,y)=>A(x,N(y));
function M(x,y){let z=[x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1]];return [dn(Math.min(...z)),up(Math.max(...z))]}
function D(x,y){if(y[0]<=0&&y[1]>=0)throw Error("division interval meets zero");return M(x,[dn(1/y[1]),up(1/y[0])])}
function sq(x){if(x[0]>=0)return [Math.max(0,dn(x[0]*x[0])),up(x[1]*x[1])];if(x[1]<=0)return sq(N(x));return [0,up(Math.max(x[0]*x[0],x[1]*x[1]))]}
function sqrtI(x){if(x[0]<0)throw Error("sqrt negative");let a=Math.sqrt(x[0]),b=Math.sqrt(x[1]);if(a>0)while(up(a*a)>x[0])a=dn(a);while(dn(b*b)<x[1])b=up(b);return [a,b]}
function pow(x,n){let y=I(1);while(n){if(n%2)y=M(y,x);n=Math.floor(n/2);if(n)x=sq(x)}return y}
function ataninverse(k){let x=D(I(1),I(k)),xx=sq(x),term=x,y=I(0);for(let j=0;j<30;j++){y=A(y,j%2?N(D(term,I(2*j+1))):D(term,I(2*j+1)));term=M(term,xx)}let e=up(term[1]/61);return A(y,[-e,e])}
const PI=S(M(I(16),ataninverse(5)),M(I(4),ataninverse(239)));
// sin/cos Taylor, |x|<=4. Bound omitted alternating term via interval recurrence.
function trig(x,cos){const xx=sq(x);if(Math.max(Math.abs(x[0]),Math.abs(x[1]))>4)throw Error("outside trig domain");let term=cos?I(1):x,y=term;
 for(let j=1;j<=28;j++){const a=cos?2*j-1:2*j,b=a+1;term=D(M(N(term),xx),I(a*b));y=A(y,term)}
 const a=cos?57:58,b=a+1;const next=D(M(N(term),xx),I(a*b));const e=up(Math.max(Math.abs(next[0]),Math.abs(next[1])));return A(y,[-e,e]);
}
const sin=x=>trig(x,false),cos=x=>trig(x,true);
// Directed log from dyadic scaling and positive atanh series.
function logNear(y){const t=D(S(I(y),I(1)),A(I(y),I(1))),t2=sq(t);let term=t,sum=I(0);
 for(let j=0;j<32;j++){sum=A(sum,D(term,I(2*j+1)));term=M(term,t2)}
 const tail=D(M(I(2),term),M(I(65),S(I(1),t2)));
 return A(M(I(2),sum),[0,Math.max(0,tail[1])]);
}
const LOG2=logNear(2);
function logPoint(x){if(!(x>0&&Number.isFinite(x)))throw Error("log positive");let y=x,k=0;while(y<1){y*=2;k--}while(y>=2){y/=2;k++}return A(logNear(y),M(I(k),LOG2))}
function logI(x){return [logPoint(x[0])[0],logPoint(x[1])[1]]}

const nonneg=x=>[Math.max(0,x[0]),Math.max(0,x[1])];
function clamp(x,a,b){const y=[Math.max(a,x[0]),Math.min(b,x[1])];if(y[0]>y[1])throw Error("empty enclosure");return y}
// On q∈[-pi,pi], monotonic pieces give tighter sin/cos range than interval Taylor.
function trigRange(x,c){const a=trig(I(x[0]),c),b=trig(I(x[1]),c);let y=[Math.min(a[0],b[0]),Math.max(a[1],b[1])];
 if(c){if(x[0]<=0&&x[1]>=0)y[1]=1;if(x[0]<=-PI[0]||x[1]>=PI[0])y[0]=-1}
 else{let h=D(PI,I(2));if(x[0]<=h[1]&&x[1]>=h[0])y[1]=1;if(x[0]<=-h[0]&&x[1]>=-h[1])y[0]=-1}
 return clamp(y,-1,1);
}
const inputN=288,L=3,J=6,m=J-1;
function binTable(n){let tab=[];for(let i=0;i<n;i++){let p=[M(PI,D(I(i),I(n)))[0],M(PI,D(I(i+1),I(n)))[1]];let row=[];
 for(let l=-1;l<=1;l++){const q=D(A(p,M(I(2*l),PI)),I(3));const c=trigRange(q,true),s=trigRange(q,false),k=nonneg(S(I(1),c)),h=D(A(I(1),M(I(2),c)),I(3));row.push({c,s,k,h:pow(sq(h),m)})}
 tab.push(row)}return tab}
function coreTuple(tab,idx){let u=[I(0),I(0),I(0),I(0)],lf=I(0),principal;
 for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)for(let d=0;d<3;d++){
  let js=[a,b,c,d],x=js.map((j,i)=>tab[idx[i]][j]),k0=I(0),omega2=I(1),h=I(1),ss=I(0);
  for(let i=0;i<4;i++){k0=A(k0,x[i].k);ss=A(ss,sq(x[i].s));h=M(h,x[i].h);for(let j=i+1;j<4;j++)omega2=A(omega2,M(I(2),M(x[i].k,x[j].k)))}
  const k=S(k0,I(1)),om=sqrtI(clamp(omega2,1,Infinity)),den0=k[1]<0?D(ss,S(om,k)):A(om,k),den=clamp(den0,Math.max(0,k0[0]),Infinity);
  if(a===1&&b===1&&c===1&&d===1){principal={x,om,k,den,h};continue}
  if(den[0]<=0)throw Error("nonprincipal denominator");
  let af=clamp(D(den,M(I(2),om)),0,1);const ratio=M(I(.5),A(I(1),D(k,om)));af=clamp(af,Math.max(0,ratio[0]),Math.min(1,ratio[1]));lf=A(lf,M(I(3),logI(af)));
  for(let i=0;i<4;i++)u[i]=A(u[i],D(M(h,x[i].s),den));
 }
 u=u.map(z=>D(z,I(3)));const {x,om,k,den,h}=principal,Dp=M(I(9),den),dp=x.map(z=>M(I(3),z.s));
 let usq=I(0),dot=I(0);for(let i=0;i<4;i++){usq=A(usq,sq(u[i]));dot=A(dot,M(dp[i],u[i]))}
 let H=A(A(M(Dp,A(I(1),usq)),M(I(2),M(h,dot))),M(sq(h),nonneg(S(om,k))));
 H=clamp(H,Math.max(0,Dp[0]),Infinity);
 if(H[0]<=0)throw Error("principal denominator "+idx+" H="+H);
 return {log:A(lf,M(I(3),logI(D(H,M(I(18),om))))),wave:M(I(6),S(I(1),clamp(D(Dp,H),0,1)))};
}
function weight(idx){const counts={};for(let j of idx)counts[j]=(counts[j]||0)+1;let w=24;for(let n of Object.values(counts))for(let i=2;i<=n;i++)w/=i;return w}
function run(n){if(inputN%(2*n))throw Error("exact AP equal-bin count");const tab=binTable(n);let sum=I(0),dsum=I(0),cnt=0,total=0,lo=Infinity,hi=-Infinity;
 for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++)for(let l=k;l<n;l++){const idx=[i,j,k,l],w=weight(idx),v=coreTuple(tab,idx);sum=A(sum,M(I(w),v.log));dsum=A(dsum,M(I(w),v.wave));cnt++;total+=w;lo=Math.min(lo,v.log[0]);hi=Math.max(hi,v.log[1]);}
 if(total!==n**4)throw Error("orbit weight");return {L,J,n0:inputN,m,coarseModes:inputN**4,fineModes:(inputN*3)**4,bins:n,orbits:cnt,totalWeight:total,logLambdaPerCoarseSite:D(sum,I(total)),dlogLambdaDzPerCoarseSite:D(dsum,I(total)),boxRange:[lo,hi]}
}
const bins=(typeof process!=="undefined"&&process.argv[2])?Number(process.argv[2]):8;
if(!Number.isInteger(bins)||bins<1||bins>inputN/2)throw Error("bin count");
console.log(JSON.stringify(run(bins)));
