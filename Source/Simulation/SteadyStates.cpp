#include "SteadyStates.h"

// #include <Eigen/Eigenvalues>
#include "Simulation.h"
#include "Settings.h"
#include <regex>
#include <stack>
#include <cctype>
#include "PAC.h" //for ParseModel

using namespace std;
using namespace juce;
// using Eigen::MatrixXd;

///////////////////////////////////////////////////////////
///////////////// out of class functions /////////////////
///////////////////////////////////////////////////////////

// Function to check if a character is an operator
bool isOperator(char c)
{
  return (c == '+' || c == '-' || c == '*' || c == '/');
}

// Fonction to perform arithmetic operation between two operands
long double applyOperation(long double a, long double b, char op)
{
  switch (op)
  {
  case '+':
    return (a + b);
  case '-':
    return (a - b);
  case '*':
    return (a * b);
  case '/':
    if (b != 0)
      return (a / b);
    else
    {
      LOGERROR("Division par zéro !");
      jassertfalse;
    }
  case '^':
    return pow(a, b);
    break;

  default:
  {
    LOGERROR("Opérateur invalide !");
    jassertfalse;
  }
    break;
  }

  return 0.; //unreachable
}

// Function to evaluate formal expression
// input argument : string containing operations to perform, such as :
// "1 + 3*2 - 2^4/6"
// can handle operators '+', '-', '*', '/', '^' and their relative priority
// can't handle stuff such as brackets
// spaces do not matter, function will ignore them.
long double evaluate_expression(const string &expr)
{
  // remove all spaces from input expression which can trigger unexpected behaviors
  string expression = expr;
  while (expression.find_first_of(" ") != expression.npos)
    expression.erase(expression.find_first_of(" "), 1);

  // case where string to evaluate starts with '+' or '-' will be pathological
  // --> add operand '0.' at the beginning of the string
  if (expression[0] == '-' || expression[0] == '+')
    expression = "0." + expression;

  stack<long double> operandStack;
  stack<char> operatorStack;

  for (size_t i = 0; i < expression.length(); ++i)
  {
    if (expression[i] == ' ')
      continue; // Ignore spaces, already taken into account but you never know

    // cout << expression[i] << endl;

    if (isdigit(expression[i])) // first case : character is a digit
    {
      // cout << "--> is a digit" << endl;
      //  Extract complete operand of expression
      string operandStr;
      while (i < expression.length() && (isdigit(expression[i]) || expression[i] == '.'))
      {
        operandStr += expression[i];
        i++;
      }
      i--;

      // convert current chain into a long double and put it in the operand stack
      operandStack.push(stold(operandStr));
      // cout << "\tadded operand " << operandStr << " converted to " << stold(operandStr) << endl;
    }

    // if encountering a power operation, perform it straight away
    else if (expression[i] == '^')
    {
      // cout << "power operator ! " << endl;
      char op = expression[i];

      long double operand1 = operandStack.top();
      operandStack.pop();

      // operand2 should be next operand, extract it
      i++;
      string operandStr;
      while (i < expression.length() && (isdigit(expression[i]) || expression[i] == '.'))
      {
        operandStr += expression[i];
        i++;
      }
      i--;
      long double operand2 = stold(operandStr);

      operandStack.push(applyOperation(operand1, operand2, op));

      // cout << "op --> " << operand1 << " " << op << " " << operand2 << " = " << applyOperation(operand1, operand2, op) << endl;
    }

    // 3rd case : when encountering an operator different than '^', perform calculation respecting priority rules
    else if (isOperator(expression[i]))
    {
      // cout << "is operator" << endl;

      // perform all previous '*' and '/' operations if current expression is '+' or '-'
      while (!operatorStack.empty() &&
           isOperator(operatorStack.top()) &&
           ((expression[i] != '*' && expression[i] != '/') ||
          (operatorStack.top() == '*' || operatorStack.top() == '/')))
      {
        char op = operatorStack.top();
        operatorStack.pop();

        long double operand2 = operandStack.top();
        operandStack.pop();

        long double operand1 = operandStack.top();
        operandStack.pop();

        operandStack.push(applyOperation(operand1, operand2, op));

        // cout << "op --> " << operand1 << " " << op << " " << operand2 << " = " << applyOperation(operand1, operand2, op) << endl;
      }

      // Add current operator to stack operators
      operatorStack.push(expression[i]);
    }

    else
    {
      string bad = {expression[i]};
      LOG("Warning : non-valid caracter in expression, return 0. ! Bad wharacter is : '" + bad + "'");
      return 0.;
    }

  } // end for loop over characters of string expression

  // cout << "performing remaining operations" << endl;

  // Perform remaining operations
  while (!operatorStack.empty())
  {
    char op = operatorStack.top();
    operatorStack.pop();

    long double operand2 = operandStack.top();
    operandStack.pop();

    long double operand1 = operandStack.top();
    operandStack.pop();

    operandStack.push(applyOperation(operand1, operand2, op));

    // cout << "op --> " << operand1 << " " << op << " " << operand2 << " = " << applyOperation(operand1, operand2, op) << endl;
  }

  // operand stack eventually contains result of operations
  // cout << expression << " = " << operandStack.top() << endl;
  if (!operandStack.empty())
    return operandStack.top();
  else
  {
    LOG("Warning : Problem when evaluating string expression, returning 0");
    return 0.;
  }
} // end func


///////////////////////////////////////////////////////////
///////////////// SteadyState METHODS /////////////////
///////////////////////////////////////////////////////////


SteadyState::SteadyState(const SteadyState& _sst)
{
  state.clear();
  for (auto & p : _sst.state)
    state.add(make_pair(p.first, p.second));
  
  isBorder = _sst.isBorder;
  warning = _sst.warning;
  positiveEigenVal = _sst.positiveEigenVal;
  isStable = _sst.isStable;
  isPartiallyStable = _sst.isPartiallyStable;
  isDiagonalized = _sst.isDiagonalized;
  
  eigenvalues.clear();
  for (auto & ev : _sst.eigenvalues)
    eigenvalues.add(ev);
  
  eigenvectors.clear();
  for (auto & ev : _sst.eigenvectors)
    eigenvectors.add(ev);
}


SteadyState::SteadyState(var data, bool& isValid)
{
  if (data.isVoid())
  {
    isValid = false;
    return;
  }

  if (data.getDynamicObject() == nullptr)
  {
    isValid = false;
    return;
  }

  state.clear();
  eigenvalues.clear();
  eigenvectors.clear();
  
  // init isBorder
  if (data.getDynamicObject()->hasProperty("isBorder"))
  {
    if (data.getDynamicObject()->getProperty("isBorder").isBool())
      isBorder = data.getDynamicObject()->getProperty("isBorder").operator bool();
    else
    {
      LOGWARNING("Wrong Steady State format (boolean isBorder) in JSON file.");
      isValid = false;
      return;
    }
  }
  
  // init isStable
  if (data.getDynamicObject()->hasProperty("isStable"))
  {
    if (data.getDynamicObject()->getProperty("isStable").isBool())
      isStable = data.getDynamicObject()->getProperty("isStable").operator bool();
    else
    {
      LOGWARNING("Wrong Steady State format (boolean isStable) in JSON file.");
      isValid = false;
      return;
    }
  }
  
  // init isPartiallyStable
  if (data.getDynamicObject()->hasProperty("isPartiallyStable"))
  {
    if (data.getDynamicObject()->getProperty("isPartiallyStable").isBool())
      isPartiallyStable = data.getDynamicObject()->getProperty("isPartiallyStable").operator bool();
    else
    {
      LOGWARNING("Wrong Steady State format (boolean isPartiallyStable) in JSON file.");
      isValid = false;
      return;
    }
  }
  
  // init N positive eigenvalues
  if (data.getDynamicObject()->hasProperty("positiveEigenVal"))
  {
    if (data.getDynamicObject()->getProperty("positiveEigenVal").isInt())
      positiveEigenVal = data.getDynamicObject()->getProperty("positiveEigenVal").operator int();
    else
    {
      LOGWARNING("Wrong Steady State format (int positiveEigenVal) in JSON file.");
      isValid = false;
      return;
    }
  }
  
  
  // init steady state concentration coordinates
  if (data.getDynamicObject()->hasProperty("State"))
  {
    if (!data.getDynamicObject()->getProperty("State").isArray())
    {
      LOGWARNING("Wrong Steady State format in JSON file.");
      isValid = false;
      return;
    }
    
    Array<var> * arrv = data.getDynamicObject()->getProperty("State").getArray();
    
    for (auto & v : *arrv)
    {
      String name = v["entity"];
      SimEntity * e = Simulation::getInstance()->getSimEntityForName(name);
      if (e == nullptr)
      {
        LOGWARNING("Entity in JSON file has no correspondance in simul");
        isValid = false;
        return;
      }
      float conc = v["conc"];
      state.add(make_pair(e, conc));
    }
  }

  // init steady state eigen modes
  if (data.getDynamicObject()->hasProperty("EigenModes"))
  {
    if (!data.getDynamicObject()->getProperty("EigenModes").isArray())
    {
      LOGWARNING("EigenModes has wrong format in JSON file.");
      isValid = false;
      return;
    }
    
    Array<var> * arrv = data.getDynamicObject()->getProperty("EigenModes").getArray();
    
    for (auto & vem : *arrv)
    {
      // read eigenvalue
      int index = vem["eigenIndex"];
      float eigenValReal = vem["eigenValReal"];
      float eigenValImag = vem["eigenValImag"];
      Eigenvalue eigenval = {eigenValReal, eigenValImag};
      eigenvalues.add(eigenval);

      // read eigenvector
      if (vem.getDynamicObject()->hasProperty("Eigenvector"))
      {
        if (!vem.getDynamicObject()->getProperty("Eigenvector").isArray())
        {
          LOGWARNING("Eigenvector not properly formatted");
          isValid = false;
          return;
        }

        juce::Array<var> * vev = vem.getDynamicObject()->getProperty("Eigenvector").getArray();
        Eigenvector eigenvec;
        for (auto & v : *vev)
        {
          String coord = v["coord"];
          float real = v["real"];
          float imag = v["imag"];
          std::complex<float> c(real, imag);
          eigenvec.add(c);
        }
        eigenvectors.add(eigenvec);  
      }
    } // end loop over eigen modes
  } // end reading EigenModes section

  if (eigenvalues.size() != eigenvectors.size())
  {
    LOGWARNING("Eigenvalues and eigenvectors cardinals differ. Steady state not added.");
    isValid = false;
    return;
  }

}




var SteadyState::toJSONData()
{
  var data = new DynamicObject();
  
  // basic information on steady state
  data.getDynamicObject()->setProperty("isBorder", isBorder);
  data.getDynamicObject()->setProperty("isStable", isStable);
  data.getDynamicObject()->setProperty("isPartiallyStable", isPartiallyStable);
  data.getDynamicObject()->setProperty("positiveEigenVal", positiveEigenVal);
  
  // steady state coordinates
  var vst;
  for (auto st : state)
  {
    //cout << "\t" << st.first->name << " --> " << st.second << endl;
    var v = new DynamicObject();
    v.getDynamicObject()->setProperty("entity", st.first->name);
    v.getDynamicObject()->setProperty("conc", st.second);
    vst.append(v);
  }
  data.getDynamicObject()->setProperty("State", vst);

  // steady state eigenvalues and eigenvectors
  var vev;
  for (int k=0; k<eigenvalues.size(); k++)
  {
    var v = new DynamicObject();
    v.getDynamicObject()->setProperty("eigenIndex", k);
    v.getDynamicObject()->setProperty("eigenValReal", eigenvalues.getUnchecked(k).real);
    v.getDynamicObject()->setProperty("eigenValImag", eigenvalues.getUnchecked(k).imag);

    // eigenvector
    Eigenvector evec = eigenvectors.getUnchecked(k);
    var v2;
    for (int k2=0; k2<evec.size(); k2++)
    {
      var v3 = new DynamicObject();
      v3.getDynamicObject()->setProperty("coord", state.getUnchecked(k2).first->name);
      v3.getDynamicObject()->setProperty("real", evec.getUnchecked(k2).real());
      v3.getDynamicObject()->setProperty("imag", evec.getUnchecked(k2).imag());
      v2.append(v3);
    }
    v.getDynamicObject()->setProperty("Eigenvector", v2);
    vev.append(v);    
  }
  data.getDynamicObject()->setProperty("EigenModes", vev);

  return data;
}


///////////////////////////////////////////////////////////
///////////////// SteadyStatelist METHODS /////////////////
///////////////////////////////////////////////////////////

juce_ImplementSingleton(SteadyStateslist)


SteadyStateslist::~SteadyStateslist()
{
  stopThread(500);
}

void SteadyStateslist::printOneSteadyState(SteadyState &sst)
{
  ostringstream out;
  out.precision(5);
  //out << "isStable : " << sst.isStable;
  //out << "\tisBorder : " << sst.isBorder;
  //out << "\tstate = ";
  out << fixed << "(";
  for (auto &c : sst.state)
    out << "[" << c.first->name << "]=" << c.second << ", ";
  out << ")";
  //out << endl;
  //out << "Eigenmodes:" << endl;
  //for (int k=0; k<sst.eigenvalues.size(); k++)
  //{
  //  out << "eigenmode #" << k << endl;
  //  Eigenvalue eval = sst.eigenvalues.getUnchecked(k);
  //  Eigenvector evec = sst.eigenvectors.getUnchecked(k);
  //  out << "\tlambda" << " = (" << eval.real << " , " << eval.imag << ")" << endl;
  //  out << "\t vec : " << endl;
  //  for (auto & coord : evec)
  //    out << "\t\t(" << coord.real()  << " , " << coord.imag() << ")" << endl;
  //}
  LOG(out.str());
}

////////////////////////////////////////////////////:

void SteadyStateslist::printSteadyStates()
{
  for (auto &s : arraySteadyStates)
  {
    printOneSteadyState(s);
  }
}


void SteadyStateslist::printSteadyStatesToFile()
{
  ofstream out, outCSV;
  out.open("steadyStates.txt", ofstream::out | ofstream::trunc);
  outCSV.open("steadyStates.csv", ofstream::out | ofstream::trunc);
  out << "----- Steady States list -----\n\n";
  int count = 0;
  for (auto& se : simul->entities)
  {
    string comma = (count == simul->entities.size()-1) ? "" : ",";
    outCSV << se->name << comma;
    count++;
  }
  outCSV << ",isStable,isBorder,isPartiallyStable,order" << endl;
  count=0;
  for (auto & sst : arraySteadyStates)
  {
    out << "Steady state #" << count << endl;
    out << "\tis stable ? --> " << sst.isStable << endl;
    out << "\tis border ? --> " << sst.isBorder << endl;
    out << "\tis partially stable ? --> " << sst.isPartiallyStable << endl;
    out << "\tNumber of unstable eigenVec : " << sst.positiveEigenVal << endl;
    out << "\tComposition :" << endl;
    out.precision(10);
    int count2=0;
    for (auto &c : sst.state)
    {
      out << "\t\t[" << c.first->name << "] = " << c.second << endl;
      std::string comma = count2 == sst.state.size()-1 ? "" : ",";
      outCSV << c.second << comma;
      count2++;
    }
    outCSV << "," << sst.isStable << "," << sst.isBorder << "," << sst.isPartiallyStable;
    outCSV << "," << sst.positiveEigenVal << std::endl;
    out.precision(5);
    out << "\t-- eigenvalues -- " << sst.eigenvalues.size() << endl;
    //jassert(sst.eigenvalues.size() == sst.eigenvectors.size());
    for (auto& ev : sst.eigenvalues)
    {
      out << ev.real << "\t+ " << ev.imag << " i" << endl;
    }
    count++;
    out << endl;
  }
}

////////////////////////////////////////////////////:

void SteadyStateslist::clear()
{
  arraySteadyStates.clear();
  nGlobStable = 0;
  nPartStable = 0;
  nSaddle = 0;
  //stableStates.clear();
  //partiallyStableStates.clear();
}


void SteadyStateslist::cleanLocalFolder()
{
  Array<string> filenames;
  filenames.add("dummy.txt");
  filenames.add("msolveSteadyConstraints.ms");
  filenames.add("msolveSteadyOutput.ms");
  filenames.add("msolvesteadylog.txt");
  
  string command = "rm ";
  for (auto & file : filenames)
  {
    ifstream iffile(file.c_str());
    if (iffile.good())
    {
      command += " " + file;
    }
  }
  system(command.c_str());
  
}


void SteadyStateslist::requestSteadyStateCalculation()
{
  computeSteadyStates();
}



void SteadyStateslist::computeSteadyStates()
{
  startThread();
}


void SteadyStateslist::setSteadyStates(juce::Array<SteadyState> _ssts)
{
  clear();
  for (auto & sst: _ssts)
    arraySteadyStates.add(sst);
  simul->updateParams();
}



void SteadyStateslist::run()
{
  sstNotifier.addMessage(new SteadyStateEvent(SteadyStateEvent::WILL_START));

  // mark beginning of computation
  state = Calculating;

  simul->isComputing = true;
  simul->shouldStop = false;
  // measure time

  uint32 startTime = Time::getMillisecondCounter();


  // computeWithZ3(); // search for stationnary points
  bool success = computeWithMSolve(); // search for stationnary points
  if (!success)
  {
    simul->updateParams();
    state = Idle;
    return;
  }
  // print z3/msolve execution time
  simul->isComputing = false;
  if (simul->shouldStop)
  {
    LOG("Computation stopped manually");
    simul->shouldStop = false;
  }
  LOG("Execution time: " << String(Time::getMillisecondCounter() - startTime) << " ms");
  //simul->shouldUpdate = true;
  //simul->simNotifier.addMessage(new Simulation::SimulationEvent(Simulation::SimulationEvent::UPDATEPARAMS, simul));

  // evaluate stability of stationnary points

  computeJacobiMatrix(); // formally calculate jacobi matrix of chemical reaction network

  evaluateSteadyStatesStability();

  // call update method of simu to include results from steady state calculations
  simul->updateParams();

  state = Idle;
  sstNotifier.addMessage(new SteadyStateEvent(SteadyStateEvent::FINISHED));

}

void SteadyStateslist::setZ3path()
{
  if (z3path != "") // already has been done
    return;
  vector<string> z3commands;
  z3commands.push_back("z3");
  z3commands.push_back(Settings::getInstance()->pathToz3->stringValue().toStdString());

  for (int z3id = 0; z3id <= 1; z3id++)
  {

    z3path = z3commands[z3id];
    string z3command = z3path + " z3test.smt2 > testResult.txt";
    ofstream testFile;
    testFile.open("z3test.smt2", ofstream::out | ofstream::trunc);
    testFile << "(assert true)" << endl;
    testFile << "(check-sat)" << endl;
    testFile.close();
    //const int satReturnValue = system(z3command.c_str());
    ifstream sol_file("testResult.txt");
    string testSat;

    sol_file >> testSat;

    if (testSat == "sat")
    {
      break;
    }

    if (z3id == 0)
      LOG("z3 not accessible directly, using path specified in Settings: " + z3commands[1]);
    else
    {
      LOG("z3 path failed, aborting");
      return;
    }
  }
  // add timeout
  int timeout = Settings::getInstance()->z3timeout->intValue();
  if (timeout > 0)
  {
    z3path += " -t:" + to_string(timeout);
  }
}

void SteadyStateslist::computeWithZ3()
{
  clear();

  // compute steady states
  setZ3path();
  LOG("Computing steady states with Z3...");
  // set idSAT for entities and reactions
  simul->affectSATIds();
  /*
  int idSAT = 0;
  for (auto &e : simul->entities)
  {
    idSAT++;
    e->idSAT = idSAT;
  }
  idSAT = 0;
  for (auto &r : simul->reactions)
  {
    idSAT++;
    r->idSAT = idSAT;
  }
  */

  string inputFile = "steadyConstraints.smt2";
  string outputFile = "steadyOutput.txt";
  // string steadyFile= "SteadyStates.txt";

  string z3Command = z3path + " " + inputFile + " > " + outputFile + " 2> steadylog.txt";
  // bool printPACsToFile = Settings::getInstance()->printPACsToFile->boolValue();

  std::cout << inputFile << std::endl;  // #erase
  std::cout << outputFile << std::endl; // #erase

  stringstream clauses;

  // decimal printing of floats
  // clauses << fixed << setprecision(10);

  //------ pretty printing -------
  clauses << "(set-option :pp.decimal true)\n";
  clauses << "(set-option :pp.decimal_precision 7)\n";

  //------------declare variables------------

  // concentrations of entities
  for (auto &e : simul->entities)
  {
    clauses << "(declare-const conc" << e->idSAT << " Real)\n";
  }

  // flows of reactions
  for (auto &r : simul->reactions)
  {
    clauses << "(declare-const flow" << r->idSAT << " Real)\n";
  }

  // ------------ constraints ------------
  // 1. concentrations are positive
  for (auto &e : simul->entities)
  {
    clauses << "(assert (>= conc" << e->idSAT << " 0))\n";
  }

  // 2. flows computation
  for (auto &r : simul->reactions)
  {
    clauses << "(assert (= flow" << r->idSAT << " (+";
    // assocrate
    clauses << fixed << setprecision(5) << " (* " << r->assocRate;
    for (auto &e : r->reactants)
    {
      clauses << " conc" << e->idSAT;
    }
    clauses << ")";
    // dissociate
    if (r->isReversible)
    {
      clauses << " (* -1. " << r->dissocRate;
      for (auto &e : r->products)
      {
        clauses << " conc" << e->idSAT;
      }
      clauses << ")";
    }
    else
    {
      clauses << "0";
    }
    clauses << ")))\n";
  }

  // 3. steady state
  for (auto &e : simul->entities)
  {
    clauses << "(assert (= (+";
    // reactions
    for (auto &r : simul->reactions)
    {
      int stoc = 0;
      for (auto &reac : r->reactants)
      {
        if (reac == e)
        {
          stoc--;
        }
      }
      for (auto &prod : r->products)
      {
        if (prod == e)
        {
          stoc++;
        }
      }
      if (stoc != 0)
      {
        clauses << " (* " << stoc << " flow" << r->idSAT << ")";
      }
    }
    // creation
    clauses << " " << e->creationRate;
    // destruction
    clauses << " (* -1. " << e->destructionRate << " conc" << e->idSAT << ")";
    clauses << ") 0))\n";
  }

  stringstream modClauses; // additional clauses forbidding some models

  // int maxSteadyStates=Settings::getInstance()->maxSteadyStates->intValue();
  int maxSteadyStates = 4;
  int numStS;
  for (numStS = 0; numStS < maxSteadyStates; numStS++)
  {

    if (simul->shouldStop)
      break;

    ofstream inputStream(inputFile);
    inputStream << clauses.str();
    inputStream << modClauses.str();
    inputStream << "(check-sat)\n";
    inputStream << "(get-model)\n";

    inputStream.close();
    system(z3Command.c_str());

    ifstream outputStream(outputFile);
    if (!outputStream)
    {
      cerr << "Failed to open file: " << outputFile << endl;
      return;
    }

    string z3Output((istreambuf_iterator<char>(outputStream)),
            istreambuf_iterator<char>());

    // test if satisfiable
    size_t newlinePos = z3Output.find('\n');
    string firstLine = z3Output.substr(0, newlinePos);
    if (firstLine == "unsat")
    {
      LOG("No more steady states");
      break;
    }
    if (firstLine == "unknown")
    {
      LOGWARNING("Z3 returned unknown on SteadyStates");
      return;
    }
    if (firstLine != "sat")
    {
      LOGWARNING("Error in Z3 output");
      system("cp steadyConstraints.smt2 steadyConstraintsError.smt2");
      return;
    }

    // print steady states
    LOG("1 Steady state found...");

    // Parse the model
    map<string, float> model = parseModelReal(z3Output);

    // add witness to the list
    SteadyState w;
    for (auto &e : simul->entities)
    {
      w.state.add(make_pair(e, model["conc" + to_string(e->idSAT)]));
    }
    arraySteadyStates.add(w);

    // add Clause forbidding concentrations to be all epsilon close to the current ones
    float _epsilon = 0.001; // to go to setting later >> HIDES CLASS MEMBER !

    modClauses << "(assert (not (and";
    int i = 0;
    for (auto &e : simul->entities)
    {
      int id = e->idSAT;
      modClauses << " (< (abs (- conc" << e->idSAT << " " << w.state[id].second << ")) " << _epsilon << ")";
      i++;
    }

    modClauses << ")))\n";
  }

  bool toPrint = true; // settings later
  if (numStS > 0)
  {

    LOG(String(numStS) + " Steady states found with Z3. List:");
    printSteadyStates();

    if (toPrint)
    {
      ofstream steadyFile;
      steadyFile.open("steadyFile.txt", ofstream::out | ofstream::trunc);
      int i = 0;
      for (auto &w : arraySteadyStates)
      {
        i++;
        steadyFile << "---Steady State " << i << " ---" << endl;
        int eid = 0;
        for (auto &p : w.state)
        {
          steadyFile << "[" << p.first << "]=" << p.second << endl;
          eid++;
        }
      }
      steadyFile.close();
    }
  }
  //  simul->PACsGenerated = true;
}

/////////////////////////////////////////////////////////////////////////:
/////////////////////////////////////////////////////////////////////////:
/////////////////////////////////////////////////////////////////////////:

// find most inner list elements between [...] of msolve outputs and returns them as a string list
vector<string> extract_msolve_intervals(const string &chain)
{
  vector<string> result;
  size_t pos = 0;

  while (pos != string::npos)
  {
    int start = (int)chain.find_first_of('[', pos);
    int end = (int)chain.find_first_of(']', start);
    // first '[' might not be the most inner one. Loop back from closing bracket to retrieve most inner ']'
    for (int k = end; k >= 0; k--)
    {
      if (chain[k] == '[')
      {
        start = k;
        break;
      }
    }

    // store inner list
    if (start != string::npos && end != string::npos)
    {
      string element = chain.substr(start + 1, end - start - 1);
      result.push_back(element);
      pos = end + 1;
    }
    else
    {
      break;
    }
  }

  return result;
}

/////////////////////////////////////////////////////////////////////////:
/////////////////////////////////////////////////////////////////////////:
/////////////////////////////////////////////////////////////////////////:

// input string interval has the form "A, B"
// where A and B can contain arithmetic operations
//long double evaluate_interval_center(string str_interval)
Interval evaluate_interval_center(string str_interval)
{
  
  Interval null(0., 0., 0.);

  int separator = (int)str_interval.find(',');
  if (separator == str_interval.npos)
  {
    LOG("problem in root solution interval, comma missing. return 0.");
    return null;
  }
  string sinf = "";
  string ssup = "";

  for (int k = 0; k < separator; k++)
    sinf += str_interval[k];
  for (int k = separator + 1; k < str_interval.size(); k++)
    ssup += str_interval[k];

  long double inf = evaluate_expression(sinf);
  long double sup = evaluate_expression(ssup);

  long double center = (inf + sup) / 2.;

  // cout << sinf << "\t" << ssup << endl;
  // cout << "center = " << center << endl;
  
  Interval output(center, inf, sup);

  //return center;
  return output;
}

/////////////////////////////////////////////////////////////////////////:
/////////////////////////////////////////////////////////////////////////:
/////////////////////////////////////////////////////////////////////////:

void SteadyStateslist::setMSolvepath()
{
  if (msolvepath != "") // already has been done
    return;

  msolvepath = Settings::getInstance()->pathToMSolve->stringValue().toStdString();
  msolvepath += "/";
}

/////////////////////////////////////////////////////////////////////////:
/////////////////////////////////////////////////////////////////////////:
/////////////////////////////////////////////////////////////////////////:

bool SteadyStateslist::computeWithMSolve()
{
  clear();

  //cout << "setting msolve path" << endl;
  // compute steady states
  // msolvepath = "/home/thomas/Modèles/msolve-0.6.5/msolve";
  

  
  LOG("Computing steady states with msolve...");
  // set idSAT for entities and reactions
  simul->affectSATIds();
  /*
  int idSAT = 0;
  for (auto &e : simul->entities)
  {
    idSAT++;
    e->idSAT = idSAT;
  }
  idSAT = 0;
  for (auto &r : simul->reactions)
  {
    idSAT++;
    r->idSAT = idSAT;
  }
  */

  bool testPassed = false;

  // test if msolve command is accessible
  system("msolve -h > dummy.txt");
  ifstream dummy("dummy.txt", ios::binary | ios::ate);
  // Check if the command was executed successfully, ie if file exists
	if (!dummy || dummy.tellg() == 0)
	{
		LOG("msolve not directly accessible, trying with absolute path in Settings.");
    setMSolvepath();
    LOG("msolve path set to : " + msolvepath);
    string msolvedummy = msolvepath + "/msolve -h > dummy.txt ";
    system(msolvedummy.c_str());
    ifstream dummy2("dummy.txt", ios::binary | ios::ate);
    if (!dummy2 || dummy2.tellg() == 0)
    {
      LOGWARNING("msolve not accessible with path specified");
      testPassed = false;
    }
    else
    {
      LOG("msolve path in Settings is correct.");
      testPassed = true;
    }
	}
  else
  {
    msolvepath = "";
    testPassed = true;
  }

  if (!testPassed)
  {
    LOGWARNING("msolve command not accessible, exit.");
    cleanLocalFolder();
    return false;
  }


  
  string inputFile = "msolveSteadyConstraints.ms";
  string outputFile = "msolveSteadyOutput.ms";
  // string steadyFile= "SteadyStates.txt";

  string msolveCommand = msolvepath + "msolve" + " -p 512 " + " -f " + inputFile + " -o " + outputFile + " > msolvesteadylog.txt";

  // std::cout << inputFile << std::endl;  // #erase
  // std::cout << outputFile << std::endl; // #erase

  vector<Polynom> rateVector = computeConcentrationRateVector();
  


  // clauses for msolve
  stringstream clauses;

  // first line of clause file contains variable names
  string line = "";
  for (int i = 0; i < simul->entities.size(); i++)
  {
    if (i == (simul->entities.size() - 1))
      line += "c" + to_string(i) + "\n";
    else
      line += "c" + to_string(i) + ", ";
  }
  clauses << line;

  // add a 0 on second line
  clauses << "0\n";

  // set digit precision for polynoms writing
  double factor = pow(10, ndigits);
  double epsilon = 1./factor;
  clauses << fixed << setprecision(ndigits);
  


  // transpose rate vector into as many (string) polynoms for msolve
  int count = -1;
  for (auto &poly : rateVector)
  {
    count++;
    bool isFirst = true;
    for (auto &mono : poly)
    {
      double coef = mono.coef * factor;
      // double integercoef = mono.coef;
      long int integercoef = round(coef);
      if (isFirst)
      {
        clauses << integercoef;
        isFirst = false;
      }
      else
      {
        string sign = (integercoef < 0) ? "-" : "+";
        clauses << " " << sign << " " << abs(integercoef);
      }
      for (auto &v : mono.variables)
      {
        int pow = v.second;
        if (pow > 1)
        {
          clauses << "*c" << v.first << "^" << pow;
        }
        else
        {
          clauses << "*c" << v.first;
        }
      }
    }
    if (count < (rateVector.size() - 1))
      clauses << ",\n";
  }
  


  // write clauses into txt file
  ofstream inputStream(inputFile);
  inputStream << clauses.str();
  inputStream.close();

  // launch msolve command
  system(msolveCommand.c_str());

  // retrieve output result
  ifstream outputStream(outputFile);
  if (!outputStream)
  {
    cerr << "Failed to open file: " << outputFile << endl;
    return false;
  }

  string msolveOutput((istreambuf_iterator<char>(outputStream)),
            istreambuf_iterator<char>());
  


  // cout << "MSolve out ?" << endl;
  // cout << msolveOutput << endl;

  // check if a finite number of solutions were found
  int mark1 = (int)msolveOutput.find_first_of("[");
  int mark2 = (int)msolveOutput.find_first_of(",");
  string dim = "";
  for (int k = mark1 + 1; k < mark2; k++)
    dim += msolveOutput.at(k);
  // cout << "MSolve dim ? --> " << dim << endl;

  // only treat the case where dim = 0 : there exist a finite number of steady states
  if (dim != "0")
  {
    LOG("non finite number of steady state, either none or infinite. Exiting");
    return false;
  }

  // Retrieve lists of steady state intervals from msolve output
  


  // extract all root intervals
  vector<string> list = extract_msolve_intervals(msolveOutput);
  // for (auto& element : list)
  // {
  //   cout << element << endl;
  // }
  // make sure number of msolve roots is a multiple of Nentities
  int nsol = (int)(list.size() / simul->entities.size());
  if ((list.size() % simul->entities.size()) != 0)
  {
    LOG("total number of concentration solutions isn't a multiple of Nentities. Exiting");
    return false;
  }
  

  // store according to the number of solutions
  for (int i = 0; i < nsol; i++)
  {
    // vector of increasing index
    vector<int> l(simul->entities.size(), 0);
    iota(l.begin(), l.end(), i * simul->entities.size());

		SteadyState sstate;
		bool keepState = true; // only keep positive roots
    bool isBorderState = false;
    for (auto &index : l)
    {
      
      bool iszero = isExactMSolveZero(list[index]);
      if (iszero) isBorderState = true;
      
      // convert intervals to long double
      //long double centerLd = evaluate_interval_center(list[index]);
      Interval interval = evaluate_interval_center(list[index]);
      long double centerLd = interval.center;
      
      if (!sstate.warning && interval.infbound*interval.supbound<0.)
      {
        sstate.warning = true;
      }
        
      float center = (float)centerLd; // move to float precision
      if (centerLd < -epsilon)
      {
        keepState = false;
        break;
      }
      else
      {
        int iID = index -i * simul->entities.size();
        sstate.state.add( make_pair(simul->getSimEntityForID(iID), (float)centerLd));
      }
    }
    if (keepState)
    {
      if (sstate.state.size() != simul->entities.size())
      {
        LOG("steady state size different from Nentities. State not kept.");
      }
      else
      {
        sstate.isBorder = isBorderState;
        arraySteadyStates.add(sstate);
        //cout << "--- FOLLOWING STATE IS BORDER : " << isBorderState << "----" << endl;
        //printOneSteadyState(sstate);
			}
		}
	}
  
  // print result
  string sStr = "";
  if (arraySteadyStates.size() > 1)
    sStr = 's';
  LOG(" msolve found " + to_string(arraySteadyStates.size()) + " steady state" + sStr);

	// sanity check
	// printSteadyStates();
  
  // clean folder
  cleanLocalFolder();
  
	return true;
}

/////////////////////////////////////////////////////////////////////////:
/////////////////////////////////////////////////////////////////////////:
/////////////////////////////////////////////////////////////////////////:

vector<Polynom> SteadyStateslist::computeConcentrationRateVector()
{

  // affect id to entities in reactions
  simul->affectSATIds();

  // init rate vector
  vector<Polynom> rateVector(simul->entities.size());

	// loop over reactions
	for (auto &r : simul->reactions)
  {
    
    if (!r->enabled)
      continue;
    
    
    // retrieve stoechiometry vector of current reaction
    // cout << "In reaction " << r->idSAT << endl;
    map<int, int> stoec_forward;
    map<int, int> stoec_backward;
    map<int, int> stoec;
    for (auto &reactant : r->reactants)
    {
      stoec_forward[reactant->idSAT]++;
      stoec[reactant->idSAT]--;
    }
    for (auto &product : r->products)
    {
      stoec_backward[product->idSAT]++;
      stoec[product->idSAT]++;
    }
    
    if ((double) r->assocRate < std::pow(10., -1.*ndigits))
      LOGWARNING("Reaction " + r->name + " k+ is very small, user should expect complications with msolve.");
    if ((double) r->dissocRate < std::pow(10., -1.*ndigits))
      LOGWARNING("Reaction " + r->name + " k- is very small, user should expect complications with msolve.");
    
    // build forward and backward monom of current reaction
    Monom forwardRate, backwardRate;
    forwardRate.coef = r->assocRate;
    backwardRate.coef = r->dissocRate;
    // for (auto& reac : r->reactants)
    for (auto &[id, st] : stoec_forward)
    {
      forwardRate.variables.add(make_pair(id, abs(st)));
    }
    for (auto &[id, st] : stoec_backward)
    {
      backwardRate.variables.add(make_pair(id, abs(st)));
    }
    
    //cout << "k+ = " << r->assocRate << ". k- = " << r->dissocRate << endl;
    
    /*
    // add forward monoms for each entity involved in the reaction
    for (auto &[entID, sto] : stoec_forward)
    {
      Monom mon = forwardRate;
      // multiply reaction rate by stoechiometry and add it to the rate vector
      //mon.coef *= -1.*(float)sto; // multiply rate constant by stoechiometry
      mon.coef *= (float) stoec[entID]; // multiply rate constant by stoechiometry
      rateVector[entID].add(mon);
    }
    
    // add backward monoms for each entity involved in the reaction
    if (r->isReversible)
    {
      for (auto &[entID, sto] : stoec_backward)
      {
        Monom mon = backwardRate;
        // multiply reaction rate by stoechiometry and add it to the rate vector
        //mon.coef *= (float)sto; // multiply rate constant by stoechiometry
        mon.coef *= -1. * (float) stoec[entID];
        rateVector[entID].add(mon);
      }
    }
     */
     
    

    // add forward/backward monoms for each entity involved in the reaction
    for (auto &[entID, sto] : stoec) // entity is either consumed or produced by reaction. Information carried by sign of stoechiometry
    {
      Monom mon = forwardRate;
      // multiply reaction rate by stoechiometry and add it to the rate vector
      mon.coef *= (float)sto; // multiply rate constant by stoechiometry
      rateVector[entID].add(mon);

      // opposite if reaction is reversible
      if (r->isReversible)
      {
        Monom bmon = backwardRate;
        // multiply reaction rate by (-stoechiometry) and add it to the rate vector
        bmon.coef *= -1. * (float)sto; // multiply rate constant by opposite stoechiometry
        rateVector[entID].add(bmon);
      }
    } // end loop over stoechiometry vector of reaction
    

  } // end reaction loop

  // // add creation and destruction rates for each entity
  for (int ir = 0; ir < rateVector.size(); ir++)
  {

    // cout << "entity #" << ir << " : " << simul->entities[ir]->name << endl;
    // cout << "kc = " << simul->entities[ir]->creationRate << "\tkd = " << simul->entities[ir]->destructionRate << endl;
    //  creation rate
    if (simul->entities[ir]->creationRate > 0 /*&& simul->entities[ir]->primary*/)
    {
      Monom creat;
      creat.coef = simul->entities[ir]->creationRate;
      rateVector[ir].add(creat);
    }

    if (simul->entities[ir]->destructionRate > 0)
    {
      Monom dest;
      dest.coef = -1. * simul->entities[ir]->destructionRate;
      dest.variables.add(make_pair(ir, 1)); // destruction rate has the form -kd*c_i
      rateVector[ir].add(dest);
    }
  }

  /*
   // sanity check
   int ic=-1;
   for (auto& polynomrate : rateVector)
   {
     ic++;
     cout << "entity #" << ic << endl;
     for (auto& monom : polynomrate)
       {
         cout << "-----------\n\tcoeff = " << monom.coef << endl;
         cout << "\tvars =";
         for (auto& p : monom.variables) cout << "c" << p.first << "^" << p.second << "  ";
         cout << endl;
       }
       cout << "------------" << endl;
   } // end sanity check
  */

  // factorize monoms with same variables together
  vector<Polynom> factRateVector(simul->entities.size());
  int irv = -1;
  for (auto &poly : rateVector)
  {
    irv++;
    Array<int> match;
    for (int i = 0; i < poly.size(); i++)
    {
      if (match.contains(i))
        continue;
      map<int, int> m1;
      for (auto &p : poly[i].variables)
        m1[p.first] = p.second;
      for (int j = i + 1; j < poly.size(); j++)
      {
        map<int, int> m2;
        for (auto &p : poly[j].variables)
          m2[p.first] = p.second;
        if (m1 == m2)
        {
          match.add(j);
          poly.getReference(i).coef += poly[j].coef;
        }
      } // end internal loop over monoms
    } // end first loop on monoms
    Polynom factPoly;
    for (int i = 0; i < poly.size(); i++)
    {
      if (match.contains(i))
        continue;
      factPoly.add(poly[i]);
    }
    factRateVector[irv] = factPoly;
  } // end rate Vector loop

  // sanity check
  // cout << "\n\n----- Sanity check on factorization -------" << endl;
  // int ic2=-1;
  // for (auto& polynomrate : factRateVector)
  // {
  //   ic2++;
  //   cout << "entity #" << ic2 << endl;
  //   for (auto& monom : polynomrate)
  //     {
  //       cout << "-----------\n\tcoeff = " << monom.coef << endl;
  //       cout << "\tvars =";
  //       for (auto& p : monom.variables) cout << "c" << p.first << "^" << p.second << "  ";
  //       cout << endl;
  //     }
  //     cout << "------------" << endl;
  // } // end sanity check

  return factRateVector;

} // end func computeConcentrationRateVector

/////////////////////////////////////////////////////////////////////////:
/////////////////////////////////////////////////////////////////////////:
/////////////////////////////////////////////////////////////////////////:

// function to derivate a Polynom (arg1) wrt to variable var (arg2)
Polynom SteadyStateslist::partialDerivate(const Polynom &poly, int var)
{
  Polynom derivative;
  // loop over each monom of the polynom
  for (const auto &monom : poly)
  {
    int count = 0;
    // for (int v : monom.variables) if (v == var) count++; // count occurence of variable var
    for (pair p : monom.variables)
    {
      int v = p.first;
      int pow = p.second;
      if (v == var)
        count = pow; // count occurence of variable var
    }

    // if input argument variable is in the monom
    if (count > 0)
    {
      Monom derivedMonom;
      derivedMonom.coef = monom.coef * (float)count; // power of variable is absorbed in constant coef
                               // Rebuild liste of variables removing one occurence of var
                               // bool removedOne = false;
                               // for (int v : monom.variables)
                               // {
                               //   if (v == var && !removedOne)
                               //   {
                               //     removedOne = true; // remove one occurence of var
                               //   }
                               //   else
                               //   {
                               //     derivedMonom.variables.add(v);
                               //   }
      for (pair p : monom.variables)
      {
        int v = p.first;
        int pow = p.second;
        if (v == var)
        {
          if (pow > 1) // only add strictly positive powers of current variable
          {
            derivedMonom.variables.add(make_pair(v, pow - 1));
          }
        }
        else // leave untouched variable not equal to input var argument
        {
          derivedMonom.variables.add(make_pair(v, pow));
        }
      }
      derivative.add(derivedMonom); // add monom derivative to polynome derivative
    }
  } // end monom loop

  return derivative;
} // end partialDerivate

/////////////////////////////////////////////////////////////////////////:
/////////////////////////////////////////////////////////////////////////:
/////////////////////////////////////////////////////////////////////////:

void SteadyStateslist::computeJacobiMatrix()
{
  // retrieve vector of entity rates
  vector<Polynom> rateVector = computeConcentrationRateVector();

  // set size of jacobi matrix
  jacobiMatrix.clear();
  // jacobiMatrix.resize(simul->entities.size(), simul->entities.size());

  // calculate jacobi matrix
  for (int i = 0; i < simul->entities.size(); i++)
  {
    Array<Polynom> line;
    for (int j = 0; j < simul->entities.size(); j++)
    {
      Polynom derivate = partialDerivate(rateVector[i], j);
      // jacobiMatrix[i][j] = derivate;
      line.add(derivate); // add element i,j
    }
    // add column
    jacobiMatrix.add(line);
  }

  // sanity check
  // cout << "---- Jacobi Matrix ----" << endl;
  // for (int i=0; i<simul->entities.size(); i++)
  // {
  //   for (int j=0; j<simul->entities.size(); j++)
  //   {
  //     cout << "########## element (" << i << "," << j << ") ##########" << endl;
  //     for (auto& monom : jacobiMatrix[i][j])
  //     {
  //       cout << "-----------\tcoeff = " << monom.coef << endl;
  //       cout << "\tvar =";
  //       for (auto& p : monom.variables) cout << " c" << p.first << "^" << p.second;
  //       cout << endl;
  //     }
  //   }
  // } // end sanity check
}

/////////////////////////////////////////////////////////////////////////:
/////////////////////////////////////////////////////////////////////////:
/////////////////////////////////////////////////////////////////////////:

float SteadyStateslist::evaluatePolynom(Polynom poly, SteadyState witness)
{
  float val = 0.;

  for (Monom monom : poly)
  {
    float f = monom.coef;
    for (pair p : monom.variables)
    {
      int ient = p.first;
      int pow = p.second;
      for (int k = 0; k < pow; k++)
        f *= witness.state[ient].second;
    }
    val += f;
  }
  return val;
}

/////////////////////////////////////////////////////////////////////////:
/////////////////////////////////////////////////////////////////////////:
/////////////////////////////////////////////////////////////////////////:

Eigen::MatrixXd SteadyStateslist::evaluateJacobiMatrix(SteadyState &witness)
{
  Eigen::MatrixXd jm(witness.state.size(), witness.state.size());

  // cout << "witness size : " << witness.size() << "\t";
  // cout << "JM size : " << jacobiMatrix.size() << endl;

  if (jacobiMatrix.size() != witness.state.size())
  {
    LOG("Warning : formal jacobi matrix size is incorrect, can't evaluate it properly. returning incomplete evaluation.");
    return jm;
  }

  for (int i = 0; i < witness.state.size(); i++)
  {
    if (jacobiMatrix[i].size() != witness.state.size())
    {
      cout << "witness size : " << witness.state.size() << "\t";
      cout << "JM column size : " << jacobiMatrix[i].size() << endl;
      LOG("Warning : formal jacobi matrix size is incorrect, can't evaluate it properly. returning incomplete evaluation.");
      return jm;
    }
    for (int j = 0; j < witness.state.size(); j++)
    {
      jm(i, j) = evaluatePolynom(jacobiMatrix[i][j], witness);
    }
  }

  return jm;
}

/////////////////////////////////////////////////////////////////////////:
/////////////////////////////////////////////////////////////////////////:
/////////////////////////////////////////////////////////////////////////:

//bool SteadyStateslist::isStable(Eigen::MatrixXd &jm, SteadyState &witness)
void SteadyStateslist::isStable(Eigen::MatrixXd &jm, int sst_index, bool globally)
{

  // diagonalize
   //init eigen solver objects for current jacobi matrix
  Eigen::EigenSolver<Eigen::MatrixXd> es_diag(jm);
  bool isDiag = true;
  if (es_diag.info() != Eigen::Success) // if diagonalization succeeded
  {
    LOGWARNING("Could not diagonalize Jacobian, eigenvectors not stored for this steady state.");
    isDiag = true;
   //cout << es.eigenvalues() << endl;
   //cout << es.eigenvectors() << endl;
  }

	// jacobi matrix should be always triangularizable on C
	// so I directly reach this option without bothering on diagonalization
	Eigen::ComplexSchur<Eigen::MatrixXd> cs;
	cs.compute(jm);
  
  SteadyState & witness = arraySteadyStates.getReference(sst_index);

	// just in case it failed, print a warning
	if (cs.info() != Eigen::Success)
	{
		LOG("Warning : complex schur decomposition of jacobi matrix failed. Can't decide on stability, setting true by default for the following steady state :");
    printOneSteadyState(witness);
    witness.isStable = true;
    witness.positiveEigenVal = 0;
    arraySteadyStates.setUnchecked(sst_index, witness);
		return;
	}

	// retrieve upper triangular matrix
	Eigen::MatrixXcd triang = cs.matrixT();
  
  //cout << "SteadyState::IsStable --- looking at steady state" << endl;
  //printOneSteadyState(witness);

  //cout << "--------triang. of jacobi matrix---------" << endl;
  //cout << triang << endl;

  //cout << es_diag.eigenvalues() << endl;

	// sparse signs of real part of diagonal elements
	//bool isCertain = true;
  int nPositiveEig = 0; // numer of eigenvalues with positive real parts
  arraySteadyStates.getReference(sst_index).eigenvalues.clear();
  arraySteadyStates.getReference(sst_index).eigenvectors.clear();

  // store eigenvalues and eigenvectors
  arraySteadyStates.getReference(sst_index).isDiagonalized = isDiag;

  if (isDiag)
  {
    for (int i=0; i<es_diag.eigenvalues().size(); i++)
    {
      // copy eigen value
      Eigenvalue eigenval;
      eigenval.real = es_diag.eigenvalues()(i).real();
      eigenval.imag = es_diag.eigenvalues()(i).imag();
      arraySteadyStates.getReference(sst_index).eigenvalues.add(eigenval);

      if (eigenval.real>0.)
        nPositiveEig++;
        

      // copy eigenvector
      Eigenvector eigenvec;
      auto v = es_diag.eigenvectors().col(i);
      for (int j=0; j<v.size(); j++)
      {
        std::complex<float> c(v(j).real(), v(j).imag());
        eigenvec.add(c);
      }
      arraySteadyStates.getReference(sst_index).eigenvectors.add(eigenvec);


    }

  }
  else
  {
    for (unsigned int i = 0; i < triang.rows(); i++) // loop over eigenvalues
	  {
      //cout << "\t" << triang(i, i).real() << endl;
      if (triang(i, i).real() > 0.) // maybe use epsilon instead of 0 to be more safe ?
        nPositiveEig++;
      Eigenvalue ev;
      ev.real = triang(i, i).real();
      ev.imag = triang(i, i).imag();
      arraySteadyStates.getReference(sst_index).eigenvalues.add(ev);
	}

  }

	


  //cout << "added Neigenvalues = " << arraySteadyStates.getReference(sst_index).eigenvalues.size() << endl;
  witness.positiveEigenVal = nPositiveEig;
  if (nPositiveEig == 0)
  {
    if (globally)
      witness.isStable = true;
    else
      witness.isPartiallyStable = true;
  }
  else
  {
    if (globally)
      witness.isStable = false;
    else
      witness.isPartiallyStable = false;
  }
  //cout << "witness is tagged stable ? -> " << witness.isStable << endl;
  
  // set modifications to array steady state
  arraySteadyStates.setUnchecked(sst_index, witness);
    
}

/////////////////////////////////////////////////////////////////////////:
/////////////////////////////////////////////////////////////////////////:
/////////////////////////////////////////////////////////////////////////:

//bool SteadyStateslist::isPartiallyStable(Eigen::MatrixXd &jm, SteadyState &witness)
void SteadyStateslist::isPartiallyStable(Eigen::MatrixXd &jm, int sst_index)
{
  SteadyState & witness = arraySteadyStates.getReference(sst_index);
  
	// retrieve index where witness elements are 0
	Array<int> zeroindex;
	for (int k = 0; k < witness.state.size(); k++)
	{
		if (witness.state.getReference(k).second == 0.)
			zeroindex.add(k);
	}


  // Init sub jacobi matrix
  int subsize = witness.state.size() - zeroindex.size();
  Eigen::MatrixXd subjm(subsize, subsize);

  // Retrieve elements of global jacobi matrix associated to non-zero witness element
  Array<float> eljm;
  for (int i = 0; i < witness.state.size(); i++)
  {
    if (zeroindex.contains(i))
      continue;
    for (int j = 0; j < witness.state.size(); j++)
    {
      if (zeroindex.contains(j))
        continue;
      eljm.add(jm(i, j));
    }
  }

  // sanity check on sizes
  if (eljm.size() != (subsize * subsize))
  {
    LOG("Warning, size issue with partial Jacobi Matrix");
    LOG("partial stability can't be trusted for steady state:");
    printOneSteadyState(witness);
  }

  // Fill sub jacobi matrix
  for (int i = 0; i < subsize; i++)
  {
    for (int j = 0; j < subsize; j++)
    {
      int index = j + i * subsize;
      subjm(i, j) = eljm.getReference(index);
    }
  }

  //cout << "----- Sub Jacobi Matrix-----" << endl;
  //cout << subjm << endl;

  // build sub witness state
  State subWitness;
  for (int k = 0; k < witness.state.size(); k++)
  {
    if (!zeroindex.contains(k))
      subWitness.add(witness.state.getReference(k));
  }

	isStable(subjm, sst_index, false);

}

/////////////////////////////////////////////////////////////////////////:
/////////////////////////////////////////////////////////////////////////:
/////////////////////////////////////////////////////////////////////////:

void SteadyStateslist::evaluateSteadyStatesStability()
{

  //int nss = arraySteadyStates.size(); // keep track of how many steady states there are
  
  //cout << "--- SteadyStateslist::evaluateSteadyStatesStability() ---" << endl;
  // loop over steady states
  for (int iw = arraySteadyStates.size() - 1; iw >= 0; iw--)
  {
    SteadyState witness = arraySteadyStates.getReference(iw);

    //printOneSteadyState(witness);

    if (witness.state.size() != simul->entities.size()) // just in case
    {
      arraySteadyStates.remove(iw);
      continue;
    }

    // evaluate jacobi matrx at current state vector
    Eigen::MatrixXd jm = evaluateJacobiMatrix(witness);

    //cout << "---- Jacobi Matrix ----" << endl;
    //cout << jm << endl;
    
    // is steady state globally stable ?
    //bool stable = isStable(jm, witness);
    isStable(jm, iw, true);

    
    //cout << "sst n eigenvalues : " << arraySteadyStates.getUnchecked(iw).eigenvalues.size() << endl;
    

    
    //if (stable) cout << " Steady State #" << iw << " --> stable !" << endl;
    //else cout << "--> unstable !" << endl;

    // for border steady states, check partial stability, i.e. not taking into account variables that are exactly 0
    if (arraySteadyStates.getReference(iw).isBorder)
    {
      //bool partiallyStable = isPartiallyStable(jm, witness);
      isPartiallyStable(jm, iw);
    }
    
    // keep counts for non-border steady states
    if (!arraySteadyStates.getReference(iw).isBorder)
    {
      if (arraySteadyStates.getReference(iw).isStable)
        nGlobStable++;
      else if (arraySteadyStates.getReference(iw).positiveEigenVal == 1)
        nSaddle++;
    }
    else // also keep counts for border steady states
    {
      if (arraySteadyStates.getReference(iw).isPartiallyStable)
        nPartStable++;
    }
    
    
	} // end loop over steady states
  
  /*
  int count = -1;
  for (int iw = arraySteadyStates.size() - 1; iw >= 0; iw--)
  {
    count++;
    SteadyState witness = arraySteadyStates.getReference(iw);
    cout << "sst #" << count << " border " << witness.isBorder << ". warning  " << witness.warning << ".  Npositive = " << witness.positiveEigenVal << ". is stable ? -> " << witness.isStable << ". is partially stable = " << witness.isPartiallyStable << endl;
  }
  */
  

  
  // Regularize almost zero roots, which sometimes are slightly negative
  for (auto & sst : arraySteadyStates)
  {
    for (auto & p : sst.state)
    {
      if (abs(p.second)<epsilon)
        p.second = abs(p.second);
    }
  }
  

  // print number of steady states
  string plural = (nGlobStable > 1) ? "s" : "";
  LOG("Found " + to_string(nGlobStable) + " stable steady state" + plural + " for the network.");
  for (auto &s : arraySteadyStates)
    if (!s.isBorder && s.isStable)
      printOneSteadyState(s);

  // print partially stable steady states
  plural = (nPartStable > 1) ? "s" : "";
  LOG("Found " + to_string(nPartStable) + " partially stable steady state" + plural + " for the network.");
  for (auto &s : arraySteadyStates)
    if (s.isBorder && s.isPartiallyStable)
      printOneSteadyState(s);
  
  // steady states that should be read cautiously
  int nwarnings = 0;
  for (auto & sst: arraySteadyStates)
  {
    if (sst.warning)
      nwarnings++;
  }

  if (nwarnings>0)
  {
    plural = (nwarnings > 1) ? "s" : "";
    LOGWARNING("Found " + to_string(nwarnings) + " steady state" + plural + " that should be taken with caution.");
  for (auto &s : arraySteadyStates)
    if (s.warning)
      printOneSteadyState(s);
  }
  
  
  // print steady states to file ?
  if (Settings::getInstance()->printSteadyStatesToFile)
  {
    printSteadyStatesToFile();
  }
  

} // end func evaluateSteadyStatesStability

/////////////////////////////////////////////////////////////////////////:
/////////////////////////////////////////////////////////////////////////:
/////////////////////////////////////////////////////////////////////////:

var SteadyStateslist::toJSONData()
{
  var data = new DynamicObject();

  var vsst;
  for (auto & sst : arraySteadyStates)
  {
    var v = sst.toJSONData();
    vsst.append(v);
  }
  data.getDynamicObject()->setProperty("SteadyStates", vsst);

  return data;
}

void SteadyStateslist::fromJSONData(var data)
{
  clear();
  // load steady states
  if (!data.getDynamicObject()->hasProperty("SteadyStates") || !data["SteadyStates"].isArray())
  {
     LOGWARNING("wrong Steady State format in SteadyStatesList JSON data");
    return;
  }
  
  Array<var> * sstData = data["SteadyStates"].getArray();
  for (auto & varsst : *sstData)
  {
    bool isValid = true;
    SteadyState sst(varsst, isValid);
    if (!isValid)
      continue;
    arraySteadyStates.add(sst);
    if (sst.isPartiallyStable)
      nPartStable++;
    if (sst.isStable)
      nGlobStable++;
    if (sst.positiveEigenVal == 1)
      nSaddle++;
  }
  
  // some printing
  string plural = (arraySteadyStates.size()>1) ? "s" : "";
  LOG("Imported " + to_string(arraySteadyStates.size()) + " steady state" + plural + " including:");
  plural = (nGlobStable>1) ? "s" : "";
  LOG("\t" + to_string(nGlobStable) + " globally stable state" + plural);
  plural = (nPartStable>1) ? "s" : "";
  LOG("\t" + to_string(nPartStable) + " partially stable state" + plural);
  //if ((nPartStable+nGlobStable) != arraySteadyStates.size())
  //  LOG("Number of globally stable states + partially stable states may differ. Expected behavior.");

  //printSteadyStates();
}



// they should be of type "0, 0"
// First remove space to match exactly pattern "0,0"
bool SteadyStateslist::isExactMSolveZero(string interval)
{
  // remove spaces from string
  while (interval.find(" ")!=interval.npos)
  {
    interval.erase(interval.find(" "), 1);
  }
  
  if (interval=="0,0") return true;
  return false;
}


