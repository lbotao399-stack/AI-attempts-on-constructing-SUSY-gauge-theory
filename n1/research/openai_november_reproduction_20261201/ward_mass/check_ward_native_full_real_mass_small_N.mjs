const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
function f(a,b=1n){a=BigInt(a);b=BigInt(b);const d=gcd(a,b);return[a/d,b/d];}
const A=(a,b)=>f(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),M=(a,b)=>f(a[0]*b[0],a[1]*b[1]);
function at(q,n){let s=f(0);for(let j=0;j<=n;j++)s=A(s,f((-1n)**BigInt(j),BigInt(2*j+1)*BigInt(q)**BigInt(2*j+1)));return s}
const piL=A(M(f(16),at(5,15)),M(f(-4),at(239,6)));
const S=10n**12n;
function sqrt(n){if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const y=(x+n/x)/2n;if(y>=x)return x;x=y;}}
let max={val:0,N:0},checks=0;
for(let n=3;n<18;n++){
 const N=2*n,hs=[];
 for(let i=0;i<=n;i++){
  const x=M(piL,f(i,n)), xx=M(x,x);let t=f(1),s=f(1);
  for(let j=1;j<=12;j++){t=M(t,M(f(-1,2*j*(2*j-1)),xx));s=A(s,t)}
  if(s[1]<s[0])throw Error("negative h");
  hs.push((s[1]-s[0])*S/s[1]);
 }
 let sum=0n;
 for(let i=0;i<=n;i++)for(let j=0;j<=n;j++)for(let k=0;k<=n;k++){
  if(i+j+k==0){sum+=BigInt(n)*S;continue}
  const [x,y,z]=[hs[i],hs[j],hs[k]],H=x+y+z;
  const b=H*2n<=S?2n*H*S-H*H:S*S/4n+H*S;
  const d=b+2n*(x*y+x*z+y*z), u=sqrt(S**4n/d)+1n;
  if(u*u*d<S**4n)throw Error("invalid reciprocal upper");
  sum+=u*BigInt([i,j,k].reduce((p,l)=>p*(l==0||l==n?1:2),1));checks++;
 }
 if(sum*1000n>=450n*S*BigInt(N**3))throw Error("false finite n bound "+N);
 const val=Number(sum)/(N**3*Number(S));if(val>max.val)max={val,N};
}
console.log({checks,max});
