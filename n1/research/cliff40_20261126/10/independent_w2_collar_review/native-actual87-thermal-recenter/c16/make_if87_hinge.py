from pathlib import Path
s=Path('native48_orbit_shell_sixth_hinge_close.cpp').read_text()
a=s.index(' array<array<array<I,25>,25>,25> gg{};');b=s.index(' int h,b;',a)
s=s[:a]+s[b:]
a=s.index(' int h,b;');b=s.index(' cout<<setprecision',a)
s=s[:a]+r'''
 vector<I> r2(n);vector<K>D(n);
 for(int i=0;i<n;i++){
  r2[i]=I(1)-sq(u[i]);K eq=ej({2,0,0},u[i],I(0),false).p;
  for(auto [h,b]:vector<pair<int,int>>{{3,1},{5,-1}}){auto a=F(I(h*h+1)+I(2*h*b)*u[i]);eq=prod(eq,{a[0],a[1]});}
  D[i]=size(eq,w[i]);
 }
'''+s[b:]
s=s.replace('for(int l=0;l<=2;l++){','for(int l=0;l<=0;l++){')
a=s.index('int top=24-l;Mat K0{};');b=s.index('  Mat E{};',a)
snippet=s[a:b]
snippet=snippet.replace('int top=24-l;Mat K0{};','int top=24-l;\n  auto build=[&](int h){Mat K0{};'+r'''
 array<array<array<I,25>,25>,25> gg{};gg[0][0][0]=I(1);
 for(int s=0;s<24;s++)for(int i=0;i<=s;i++)for(int j=0;j<=s;j++){
  I x=gg[s][i][j];auto &A=gg[s+1];A[i][j]=A[i][j]+I((h-2)*(h-2))*x;A[i+1][j]=A[i+1][j]+I(4*h-4)*x;A[i][j+1]=A[i][j+1]+I(4*h-4)*x;A[i+1][j+1]=A[i+1][j+1]+I(8)*x;
 }
''')+' return K0;};\n auto K0=build(6),K1=build(2);\n'
s=s[:a]+snippet+s[b:]
s=s.replace('mm(mm(K0,E),K0)','mm(mm(K0,E),K1)')
Path('native48_orbit_shell_sixth_interface87_hinge.cpp').write_text(s)
